#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

#include "memory.h"
#include "fail.h"
#include "block_header.h"
#include "address.h"

#define FREE_LIST_BUCKETS 32

struct memory {
  value* start;            // base of memory region (also used to encode pointers)
  value* end;              // one past the last word of memory
  value* heap_start;       // first word of heap (header of first heap block)
  value* heap_end;         // one past the last heap word
  value* bitmap_start;     // first bitmap word
  size_t bitmap_size_bits; // number of bits used = number of heap words

  // Segregated free lists indexed by payload size. Bucket k (k < 31) holds
  // exactly size-k blocks; bucket 31 is the catch-all for size >= 31.
  value* free_list_heads[FREE_LIST_BUCKETS];

  // Marking stack. Reused across collections to avoid repeated allocation.
  value** mark_stack;
  size_t mark_stack_cap;
  size_t mark_stack_len;
};

char* memory_get_identity(void) {
  return "mark-and-sweep GC with segregated free lists";
}

memory* memory_create(size_t total_byte_size) {
  value* memory_start = calloc(1, total_byte_size);
  if (!memory_start)
    fail("cannot allocate %zd bytes of memory", total_byte_size);
  value* memory_end = memory_start + (total_byte_size / sizeof(value));

  memory* self = calloc(1, sizeof(memory));
  if (!self) fail("cannot allocate memory");
  self->start = memory_start;
  self->end = memory_end;
  return self;
}

void memory_destroy(memory* self) {
  free(self->start);
  free(self->mark_stack);
  free(self);
}

value* memory_get_start(memory* self) {
  return self->start;
}

value* memory_get_end(memory* self) {
  return self->end;
}

// === Bitmap operations ===

// Bit i corresponds to the heap word at heap_start[i]. The bit is set when
// an allocated block starts at that word.
static inline size_t bit_index_of(memory* self, const value* block) {
  return (size_t)(block - self->heap_start);
}

// Bitmap operations are no-ops for indices >= bitmap_size_bits. This makes
// it safe to operate on a size-0 free block whose payload would conceptually
// sit at heap_end (one past the last real heap word). Such blocks have no
// payload word and therefore no bitmap bit.
static inline void bitmap_set(memory* self, size_t i) {
  if (i >= self->bitmap_size_bits) return;
  self->bitmap_start[i / 32] |= ((value)1) << (i % 32);
}

static inline void bitmap_clear(memory* self, size_t i) {
  if (i >= self->bitmap_size_bits) return;
  self->bitmap_start[i / 32] &= ~(((value)1) << (i % 32));
}

static inline int bitmap_get(memory* self, size_t i) {
  if (i >= self->bitmap_size_bits) return 0;
  return (self->bitmap_start[i / 32] & (((value)1) << (i % 32))) != 0;
}

// === Free list operations ===

// The "next" pointer of a free block is stored in its first payload word,
// encoded as the word index from the start of memory (0 means end-of-list).
// This fits in a 32-bit value as long as total memory < 2^32 words = 16 GiB.

static inline size_t bucket_for(size_t size) {
  return (size < FREE_LIST_BUCKETS - 1) ? size : (FREE_LIST_BUCKETS - 1);
}

static inline value* free_list_next(memory* self, const value* block) {
  value idx = block[0];
  return idx ? &self->start[idx] : NULL;
}

static inline void free_list_set_next(memory* self, value* block, value* next) {
  block[0] = next ? (value)(next - self->start) : 0;
}

static void free_list_push(memory* self, value* block, value size) {
  size_t bucket = bucket_for((size_t)size);
  value* head = self->free_list_heads[bucket];
  free_list_set_next(self, block, head);
  self->free_list_heads[bucket] = block;
}

static value* free_list_pop_exact(memory* self, size_t size) {
  if (size >= FREE_LIST_BUCKETS - 1) return NULL;
  value* head = self->free_list_heads[size];
  if (!head) return NULL;
  self->free_list_heads[size] = free_list_next(self, head);
  free_list_set_next(self, head, NULL);
  return head;
}

static value* free_list_pop_first_fit(memory* self, size_t size) {
  for (size_t bucket = bucket_for(size); bucket < FREE_LIST_BUCKETS; bucket++) {
    value* head = self->free_list_heads[bucket];
    if (!head) continue;

    if (bucket < FREE_LIST_BUCKETS - 1) {
      self->free_list_heads[bucket] = free_list_next(self, head);
      free_list_set_next(self, head, NULL);
      return head;
    }

    // Catch-all bucket: linear first-fit search.
    value* prev = NULL;
    value* curr = head;
    while (curr) {
      value* next = free_list_next(self, curr);
      if ((size_t)block_size(curr) >= size) {
        if (prev) free_list_set_next(self, prev, next);
        else      self->free_list_heads[bucket] = next;
        free_list_set_next(self, curr, NULL);
        return curr;
      }
      prev = curr;
      curr = next;
    }
  }
  return NULL;
}

// === Marking ===

// If `v` looks like a valid heap pointer (4-byte aligned, in heap range,
// bitmap bit set), return the physical pointer; otherwise NULL.
static value* value_to_heap_block(memory* self, value v) {
  if (v & 0x3) return NULL;                                // tagged int (low bit set) or misaligned
  value* p = addr_v_to_p(self->start, v);
  if (p < self->heap_start || p >= self->heap_end) return NULL;
  if (!bitmap_get(self, bit_index_of(self, p))) return NULL;
  return p;
}

static void mark_stack_push(memory* self, value* block) {
  if (self->mark_stack_len == self->mark_stack_cap) {
    size_t new_cap = self->mark_stack_cap ? self->mark_stack_cap * 2 : 64;
    value** new_stack = realloc(self->mark_stack, new_cap * sizeof(value*));
    if (!new_stack) fail("mark stack allocation failed");
    self->mark_stack = new_stack;
    self->mark_stack_cap = new_cap;
  }
  self->mark_stack[self->mark_stack_len++] = block;
}

static void mark_and_push(memory* self, value* block) {
  size_t bit = bit_index_of(self, block);
  if (!bitmap_get(self, bit)) return;
  bitmap_clear(self, bit);
  mark_stack_push(self, block);
}

static void scan_block_words(memory* self, value* block) {
  value size = block_size(block);
  for (value i = 0; i < size; i++) {
    value* target = value_to_heap_block(self, block[i]);
    if (target) mark_and_push(self, target);
  }
}

// Mark all reachable blocks. The single `root` argument is the current frame
// pointer (a top-frame, not in the heap). The other top-frame, if it holds
// the caller's frame, is identified via `root[1]` (parent pointer) and also
// scanned. Heap frames in the chain are reached via the normal scan path.
static void mark(memory* self, value* root) {
  self->mark_stack_len = 0;

  scan_block_words(self, root);

  // If the parent pointer references another top-frame (i.e., something
  // below the heap), scan it directly — value_to_heap_block won't follow it
  // because it's not in the heap, but its contents are still live roots.
  value parent_v = root[1];
  if (parent_v != 0 && (parent_v & 0x3) == 0) {
    value* parent = addr_v_to_p(self->start, parent_v);
    if (parent > self->start                  // safe to read header
        && parent < self->heap_start          // is a top-frame, not a heap block
        && parent != root                     // avoid double-scanning
        && block_tag(parent) == tag_RegisterFrame) {
      scan_block_words(self, parent);
    }
  }

  while (self->mark_stack_len > 0) {
    value* block = self->mark_stack[--self->mark_stack_len];
    scan_block_words(self, block);
  }
}

// === Sweeping ===

static void sweep(memory* self) {
  for (size_t b = 0; b < FREE_LIST_BUCKETS; b++)
    self->free_list_heads[b] = NULL;

  value* header_p = self->heap_start;
  value* heap_end_p = self->heap_end;

  value* free_header = NULL;     // header of accumulating free chunk (or NULL)
  size_t free_payload_size = 0;  // payload size of accumulating chunk

  while (header_p < heap_end_p) {
    value* block = header_p + HEADER_SIZE;
    value size = block_size(block);
    size_t total_size = (size_t)size + HEADER_SIZE;

    size_t bit = bit_index_of(self, block);
    int is_marked = bitmap_get(self, bit);
    // After mark phase: bit still set => unreachable allocated => must free.
    // Tag == FreeBlock => already free.
    int should_free = (block_tag(block) == tag_FreeBlock) || is_marked;

    if (should_free) {
      bitmap_clear(self, bit);
      if (!free_header) {
        free_header = header_p;
        free_payload_size = (size_t)size;
      } else {
        // Absorb this block's header word into the previous chunk's payload.
        free_payload_size += (size_t)size + HEADER_SIZE;
      }
    } else {
      // Reachable allocated block: restore its bitmap bit and flush any
      // pending free chunk to the free list.
      bitmap_set(self, bit);
      if (free_header) {
        value* free_block = free_header + HEADER_SIZE;
        block_set_tag_size(free_block, tag_FreeBlock, (value)free_payload_size);
        if (free_payload_size > 0)
          free_list_push(self, free_block, (value)free_payload_size);
        free_header = NULL;
        free_payload_size = 0;
      }
    }

    header_p += total_size;
  }

  // Flush trailing free chunk if any.
  if (free_header) {
    value* free_block = free_header + HEADER_SIZE;
    block_set_tag_size(free_block, tag_FreeBlock, (value)free_payload_size);
    if (free_payload_size > 0)
      free_list_push(self, free_block, (value)free_payload_size);
  }
}

static void collect(memory* self, value* root) {
  mark(self, root);
  sweep(self);
}

// === Public API ===

void memory_set_heap_start(memory* self, value* heap_start_ptr) {
  size_t remaining = (size_t)(self->end - heap_start_ptr);
  // bitmap_words = ceil(remaining / 33) = ceil(heap_words / 32) where
  // heap_words = remaining - bitmap_words. This gives exactly 1 bit per heap word.
  size_t bitmap_words = (remaining + 32) / 33;
  size_t heap_words = remaining - bitmap_words;

  self->bitmap_start = heap_start_ptr;
  self->bitmap_size_bits = heap_words;
  self->heap_start = heap_start_ptr + bitmap_words;
  self->heap_end = self->heap_start + heap_words;

  // memory was zero-initialised by calloc, so the bitmap is already 0.
  // Defensive: if memory is ever reused this would re-zero it.
  memset(self->bitmap_start, 0, bitmap_words * sizeof(value));

  // Create the initial free block covering the entire heap.
  if (heap_words > HEADER_SIZE) {
    value* block = self->heap_start + HEADER_SIZE;
    value size = (value)(heap_words - HEADER_SIZE);
    block_set_tag_size(block, tag_FreeBlock, size);
    free_list_push(self, block, size);
  }
}

value* memory_allocate(memory* self, tag tag, value size, value* root) {
  size_t sz = (size_t)size;
  value* block = free_list_pop_exact(self, sz);
  if (!block) block = free_list_pop_first_fit(self, sz);

  if (!block) {
    collect(self, root);
    block = free_list_pop_exact(self, sz);
    if (!block) block = free_list_pop_first_fit(self, sz);
  }

  if (!block) fail("no memory left (block of size %u requested)", size);

  value free_size = block_size(block);
  assert(free_size >= size);

  if (free_size == size) {
    block_set_tag_size(block, tag, size);
  } else {
    assert(free_size >= size + 1);
    value remainder_size = free_size - size - 1;
    value* remainder_block = block + size + 1;
    block_set_tag_size(remainder_block, tag_FreeBlock, remainder_size);
    if (remainder_size > 0)
      free_list_push(self, remainder_block, remainder_size);
    block_set_tag_size(block, tag, size);
  }

  bitmap_set(self, bit_index_of(self, block));
  return block;
}

value* memory_copy_of_block(memory* self, value* block, value* root) {
  tag t = block_tag(block);
  value size = block_size(block);
  value* copy = memory_allocate(self, t, size, root);
  memcpy(copy, block, size * sizeof(value));
  return copy;
}

void memory_free_block(memory* self, value* block) {
  value size = block_size(block);
  block_set_tag_size(block, tag_FreeBlock, size);
  if (size > 0) free_list_push(self, block, size);
  bitmap_clear(self, bit_index_of(self, block));
}

use crate::{L3Value, LOG2_VALUE_BYTES};

const MAX_TAG: L3Value = 0xFF;
const TAG_FREE_BLOCK: L3Value = 0x00;

const HEADER_SIZE: usize = 1;
const MAX_BLOCK_SIZE: usize = 0xFF_FFFF;
const FREE_LIST_BUCKETS: usize = 32;

pub struct Memory {
    content: Vec<L3Value>,
    heap_start: usize,
    bitmap_start: usize,
    bitmap_size_bits: usize,
    free_list_heads: [usize; FREE_LIST_BUCKETS],
}

impl Memory {
    pub fn new(word_size: usize) -> Memory {
        Memory {
            content: vec![0; word_size],
            heap_start: 0,
            bitmap_start: 0,
            bitmap_size_bits: 0,
            free_list_heads: [0; FREE_LIST_BUCKETS],
        }
    }

    pub fn set_heap_start(&mut self, heap_start_index: usize) {
        debug_assert!(heap_start_index < self.content.len());
        let remaining_words = self.content.len() - heap_start_index;
        let bitmap_words = (remaining_words + 32) / 33;
        let heap_words = remaining_words - bitmap_words;
        let bitmap_end = heap_start_index + bitmap_words;
        debug_assert!(bitmap_end <= self.content.len());

        self.bitmap_start = heap_start_index;
        self.bitmap_size_bits = heap_words;
        self.heap_start = bitmap_end;

        for i in self.bitmap_start..self.heap_start {
            self.content[i] = 0;
        }

        if heap_words > HEADER_SIZE {
            let block = self.heap_start + 1;
            let size = heap_words - HEADER_SIZE;
            self.set_block_header(block, TAG_FREE_BLOCK, size);
            self.free_list_push(block, size);
        }
    }

    pub fn allocate(
        &mut self,
        tag: L3Value,
        size: L3Value,
        root: usize,
        other_frame: usize,
    ) -> usize {
        debug_assert!(0 <= tag && tag <= 0xFF);
        debug_assert!(0 <= size);

        let size = size as usize;
        let mut block = self
            .free_list_pop_exact(size)
            .or_else(|| self.free_list_pop_first_fit(size));

        if block.is_none() {
            self.collect(root, other_frame);
            block = self
                .free_list_pop_exact(size)
                .or_else(|| self.free_list_pop_first_fit(size));
        }

        let block = block.unwrap_or_else(|| panic!("no more memory"));

        let free_size = self.block_size(block) as usize;
        debug_assert!(free_size >= size);

        if free_size == size {
            self.set_block_header(block, tag, size);
        } else {
            debug_assert!(free_size >= size + 1);
            let remainder_size = free_size - size - 1;
            let remainder_block = block + size + 1;
            self.set_block_header(remainder_block, TAG_FREE_BLOCK, remainder_size);
            if remainder_size > 0 {
                self.free_list_push(remainder_block, remainder_size);
            }
            self.set_block_header(block, tag, size);
        }

        let bit_index = block - self.heap_start;
        self.bitmap_set(bit_index);

        block
    }

    pub fn copy(&mut self, block: usize, root: usize, other_frame: usize) -> usize {
        let size = self.block_size(block);
        let copy = self.allocate(self.block_tag(block), size, root, other_frame);
        for i in 0..(size as usize) {
            self[copy + i] = self[block + i]
        }
        copy
    }

    pub fn free(&mut self, _block: usize) {
        let block = _block;
        let size = self.block_size(block) as usize;
        self.set_block_header(block, TAG_FREE_BLOCK, size);
        if size > 0 {
            self.free_list_push(block, size);
        }

        let bit_index = block - self.heap_start;
        self.bitmap_clear(bit_index);
    }

    pub fn mark(&mut self, root: usize, other_frame: usize) {
        let mut stack: Vec<usize> = Vec::new();
        self.mark_root_block(root, &mut stack);

        let other_addr = (other_frame << LOG2_VALUE_BYTES) as L3Value;
        if self[root + 1] == other_addr {
            self.mark_root_block(other_frame, &mut stack);
        }

        while let Some(block) = stack.pop() {
            self.scan_block_words(block, &mut stack);
        }
    }

    pub fn collect(&mut self, root: usize, other_frame: usize) {
        self.mark(root, other_frame);
        self.sweep();
    }

    pub fn block_tag(&self, block: usize) -> L3Value {
        (self[block - HEADER_SIZE] >> 24) & MAX_TAG
    }

    pub fn block_size(&self, block: usize) -> L3Value {
        self[block - HEADER_SIZE] & MAX_BLOCK_SIZE as L3Value
    }

    pub fn set_block_header(&mut self, block: usize, tag: L3Value, size: usize) {
        debug_assert!(0 <= tag && tag <= MAX_TAG);
        debug_assert!(size <= MAX_BLOCK_SIZE);

        self[block - HEADER_SIZE] = (tag << 24) | (size as L3Value)
    }

    fn free_list_bucket_for(size: usize) -> usize {
        if size < FREE_LIST_BUCKETS - 1 {
            size
        } else {
            FREE_LIST_BUCKETS - 1
        }
    }

    fn free_list_push(&mut self, block: usize, size: usize) {
        let bucket = Self::free_list_bucket_for(size);
        let head = self.free_list_heads[bucket];
        self.set_free_list_next(block, head);
        self.free_list_heads[bucket] = block;
    }

    fn free_list_pop_exact(&mut self, size: usize) -> Option<usize> {
        if size >= FREE_LIST_BUCKETS - 1 {
            return None;
        }
        let bucket = size;
        let head = self.free_list_heads[bucket];
        if head == 0 {
            return None;
        }
        let next = self.free_list_next(head);
        self.free_list_heads[bucket] = next;
        self.set_free_list_next(head, 0);
        Some(head)
    }

    fn free_list_pop_first_fit(&mut self, size: usize) -> Option<usize> {
        let start = Self::free_list_bucket_for(size);
        for bucket in start..FREE_LIST_BUCKETS {
            let head = self.free_list_heads[bucket];
            if head == 0 {
                continue;
            }
            if bucket < FREE_LIST_BUCKETS - 1 {
                let next = self.free_list_next(head);
                self.free_list_heads[bucket] = next;
                self.set_free_list_next(head, 0);
                return Some(head);
            }

            let mut prev = 0;
            let mut curr = head;
            while curr != 0 {
                let curr_size = self.block_size(curr) as usize;
                let next = self.free_list_next(curr);
                if curr_size >= size {
                    if prev == 0 {
                        self.free_list_heads[bucket] = next;
                    } else {
                        self.set_free_list_next(prev, next);
                    }
                    self.set_free_list_next(curr, 0);
                    return Some(curr);
                }
                prev = curr;
                curr = next;
            }
        }
        None
    }

    fn free_list_next(&self, block: usize) -> usize {
        self[block] as usize
    }

    fn set_free_list_next(&mut self, block: usize, next: usize) {
        self[block] = next as L3Value;
    }

    fn reset_free_list(&mut self) {
        self.free_list_heads = [0; FREE_LIST_BUCKETS];
    }

    fn heap_end(&self) -> usize {
        self.heap_start + self.bitmap_size_bits
    }

    fn is_heap_index(&self, index: usize) -> bool {
        index >= self.heap_start && index < self.heap_end()
    }

    fn mark_root_block(&mut self, block: usize, stack: &mut Vec<usize>) {
        if self.is_heap_index(block) {
            self.mark_and_push(block, stack);
        } else {
            self.scan_block_words(block, stack);
        }
    }

    fn mark_and_push(&mut self, block: usize, stack: &mut Vec<usize>) {
        let bit_index = block - self.heap_start;
        if !self.bitmap_get(bit_index) {
            return;
        }
        self.bitmap_clear(bit_index);
        stack.push(block);
    }

    fn scan_block_words(&mut self, block: usize, stack: &mut Vec<usize>) {
        let size = self.block_size(block) as usize;
        for i in 0..size {
            let value = self[block + i];
            if let Some(target) = self.value_to_heap_block(value) {
                self.mark_and_push(target, stack);
            }
        }
    }

    fn value_to_heap_block(&self, value: L3Value) -> Option<usize> {
        if value < 0 {
            return None;
        }
        let addr = value as usize;
        let mask = (1 << LOG2_VALUE_BYTES) - 1;
        if addr & mask != 0 {
            return None;
        }
        let index = addr >> LOG2_VALUE_BYTES;
        if !self.is_heap_index(index) {
            return None;
        }
        let bit_index = index - self.heap_start;
        if !self.bitmap_get(bit_index) {
            return None;
        }
        Some(index)
    }

    fn bitmap_set(&mut self, i: usize) {
        debug_assert!(i < self.bitmap_size_bits);
        let word = i / 32;
        let bit = i % 32;
        let mask = (1 as L3Value) << bit;
        self.content[self.bitmap_start + word] |= mask;
    }

    fn bitmap_clear(&mut self, i: usize) {
        debug_assert!(i < self.bitmap_size_bits);
        let word = i / 32;
        let bit = i % 32;
        let mask = (1 as L3Value) << bit;
        self.content[self.bitmap_start + word] &= !mask;
    }

    fn bitmap_get(&self, i: usize) -> bool {
        debug_assert!(i < self.bitmap_size_bits);
        let word = i / 32;
        let bit = i % 32;
        let mask = (1 as L3Value) << bit;
        (self.content[self.bitmap_start + word] & mask) != 0
    }

    fn sweep(&mut self) {
        self.reset_free_list();

        let heap_end = self.heap_end();
        let mut header_ix = self.heap_start;
        let mut free_header: Option<usize> = None;
        let mut free_payload_size: usize = 0;

        while header_ix < heap_end {
            let block = header_ix + HEADER_SIZE;
            let size = self.block_size(block) as usize;
            let total_size = size + HEADER_SIZE;

            let bit_index = block - self.heap_start;
            let is_marked = self.bitmap_get(bit_index);
            let is_free = self.block_tag(block) == TAG_FREE_BLOCK || is_marked;

            if is_free {
                self.bitmap_clear(bit_index);
                if free_header.is_none() {
                    free_header = Some(header_ix);
                    free_payload_size = size;
                } else {
                    free_payload_size += size + HEADER_SIZE;
                }
            } else {
                self.bitmap_set(bit_index);
                if let Some(free_ix) = free_header {
                    let free_block = free_ix + HEADER_SIZE;
                    self.set_block_header(free_block, TAG_FREE_BLOCK, free_payload_size);
                    if free_payload_size > 0 {
                        self.free_list_push(free_block, free_payload_size);
                    }
                    free_header = None;
                    free_payload_size = 0;
                }
            }

            header_ix += total_size;
        }

        if let Some(free_ix) = free_header {
            let free_block = free_ix + HEADER_SIZE;
            self.set_block_header(free_block, TAG_FREE_BLOCK, free_payload_size);
            if free_payload_size > 0 {
                self.free_list_push(free_block, free_payload_size);
            }
        }
    }
}

use std::ops::{Index, IndexMut};

impl Index<usize> for Memory {
    type Output = L3Value;
    fn index(&self, i: usize) -> &Self::Output {
        &self.content[i]
    }
}

impl IndexMut<usize> for Memory {
    fn index_mut(&mut self, i: usize) -> &mut Self::Output {
        &mut self.content[i]
    }
}

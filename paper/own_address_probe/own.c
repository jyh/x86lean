// D676/D677: a processor asked where XADD, XCHG and CMPXCHG store when a register of theirs is also in the address. Expected: the manual's order, the address formed from the old state.
// m[0] holds the address of m[8] (or an offset that reaches it), so a store at the address just loaded would show in m[8].
#include <stdio.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u;
static int bad, n;
static void say(const char *t, u reg, u m0, u m8, u wr, u w0, u w8) {
  int ok = reg == wr && m0 == w0 && m8 == w8; n++; bad += !ok;
  printf("%s %-28s reg %016lx m0 %016lx m8 %016lx\n", ok ? "as-computed" : "DIFFERS    ", t, reg, m0, m8);
  if (!ok) printf("   wanted                              reg %016lx m0 %016lx m8 %016lx\n", wr, w0, w8);
}
#define BASE(text, ins, wr, w0) { u m[16] __attribute__((aligned(64))); memset(m, 0, sizeof m); u a = (u)&m[0], v = (u)&m[8]; m[0] = v; m[8] = 7; u b = a; \
  __asm__ volatile(ins : "+b"(b) :: "memory", "cc"); say(text, b, m[0], m[8], wr, w0, 7); }
#define INDEX(text, ins, wr, w0) { u m[16] __attribute__((aligned(64))); memset(m, 0, sizeof m); u a = (u)&m[0] - 64, v = 128; m[0] = v; m[8] = 7; u c = 64; \
  __asm__ volatile(ins : "+c"(c) : "b"(a) : "memory", "cc"); say(text, c, m[0], m[8], wr, w0, 7); }
int main(void) {
  BASE("xaddq %rbx, (%rbx)", "xaddq %%rbx, (%%rbx)", v, a + v)
  BASE("lock xaddq %rbx, (%rbx)", "lock xaddq %%rbx, (%%rbx)", v, a + v)
  BASE("xaddl %ebx, (%rbx)", "xaddl %%ebx, (%%rbx)", (uint32_t)v, (v & ~0xffffffffull) | (uint32_t)(a + v))
  BASE("xaddb %bl, (%rbx)", "xaddb %%bl, (%%rbx)", (a & ~0xffull) | (v & 0xff), (v & ~0xffull) | ((a + v) & 0xff))
  BASE("xchgq %rbx, (%rbx)", "xchgq %%rbx, (%%rbx)", v, a)
  BASE("xchgl %ebx, (%rbx)", "xchgl %%ebx, (%%rbx)", (uint32_t)v, (v & ~0xffffffffull) | (uint32_t)a)
  INDEX("xaddq %rcx, (%rbx,%rcx)", "xaddq %%rcx, (%%rbx,%%rcx)", v, 64 + v)
  INDEX("xchgq %rcx, (%rbx,%rcx)", "xchgq %%rcx, (%%rbx,%%rcx)", v, 64)
  { u m[16] __attribute__((aligned(64))); memset(m, 0, sizeof m); u v = (u)&m[8]; m[0] = v; m[8] = 7; u a = (u)&m[0], c = 5;
    __asm__ volatile("cmpxchgq %%rcx, (%%rax)" : "+a"(a) : "c"(c) : "memory", "cc"); say("cmpxchgq %rcx, (%rax), unequal", a, m[0], m[8], v, v, 7); }
  { u a = 5; __asm__ volatile("xaddq %%rax, %%rax" : "+a"(a) :: "cc"); say("xaddq %rax, %rax", a, 0, 7, 10, 0, 7); }
  printf("PROBE %d shapes, %d differ\n", n, bad); return bad != 0;
}

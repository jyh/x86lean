/* hwprobe/cet_ops.S — D448 step (c), set AQ: the CET pair at CPL 3 with shadow stacks as the OS leaves them for this process.
   The census reads the line after each AT(...) label as a probed shape of these rows.

   C signature: void x_X(struct cio *p), with  struct cio { uint64_t rax_in, rax_out; }   offsets 0 8
   RAX := p->rax_in, the instruction at x_X_at, then p->rax_out := RAX. A fault skips the store; the caller's handler
   (sigsetjmp) records the signal and the faulting RIP instead. RBX holds `p` (callee-saved, pushed). */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif
#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

        .text

FN(x_rdsspq)
        pushq %rbx
        movq %rdi, %rbx
        movq 0(%rbx), %rax
AT(x_rdsspq_at)
        rdsspq %rax
        movq %rax, 8(%rbx)
        popq %rbx
        ret

FN(x_incsspq)
        pushq %rbx
        movq %rdi, %rbx
        movq 0(%rbx), %rax
AT(x_incsspq_at)
        incsspq %rax
        movq %rax, 8(%rbx)
        popq %rbx
        ret

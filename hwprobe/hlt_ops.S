/* hwprobe/hlt_ops.S — D444 step (c), set AO: HLT at CPL 3. The census reads the line after the AT(...) label as the probed
   shape of the `siliconTable` row `hlt`.

   C signature: void x_hlt(struct hio *p), with
       struct hio { uint64_t r[14]; uint64_t fl; }   r = RAX RBX RCX RDX RSI RDI R8 R9 R10 R11 R12 R13 R14 R15 (offsets 0..104),
                                                     fl = RFLAGS (offset 112)
   It saves the callee-saved registers, loads RFLAGS and the fourteen registers from `p` (RDI last: it holds `p`), and
   executes HLT at `x_hlt_at`. ⚠️ The setup macro is named SETUP, never LOAD: the census's form parser reads the line after
   a `LOAD`/`LOAD4` line as a probed form (D360's idiom), so a LOAD here read two non-forms (D444, measured).
   RSP and RBP are not loaded: the signal frame is built on the stack. At CPL 3 HLT raises #GP(0);
   the caller's SA_SIGINFO handler reads the faulting RIP and the registers from the context and siglongjmps out, which
   restores the callee-saved registers. If HLT ever completes, the function restores them itself and returns.

   `x_nop` is the same function with a NOP where HLT is: the PLANT (`--plant`), which must red because nothing faults. Its
   label is written without AT(...) on purpose, so the census never reads the NOP as a probed shape. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif
#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

        .text

#define SETUP                     \
        pushq %rbx;               \
        pushq %rbp;               \
        pushq %r12;               \
        pushq %r13;               \
        pushq %r14;               \
        pushq %r15;               \
        pushq %rdi;               \
        pushq 112(%rdi);          \
        popfq;                    \
        movq 0(%rdi), %rax;       \
        movq 8(%rdi), %rbx;       \
        movq 16(%rdi), %rcx;      \
        movq 24(%rdi), %rdx;      \
        movq 32(%rdi), %rsi;      \
        movq 48(%rdi), %r8;       \
        movq 56(%rdi), %r9;       \
        movq 64(%rdi), %r10;      \
        movq 72(%rdi), %r11;      \
        movq 80(%rdi), %r12;      \
        movq 88(%rdi), %r13;      \
        movq 96(%rdi), %r14;      \
        movq 104(%rdi), %r15;     \
        movq 40(%rdi), %rdi

#define RESTORE                   \
        cld;                      \
        popq %rdi;                \
        popq %r15;                \
        popq %r14;                \
        popq %r13;                \
        popq %r12;                \
        popq %rbp;                \
        popq %rbx;                \
        ret

FN(x_hlt)
        SETUP
AT(x_hlt_at)
        hlt
        RESTORE

FN(x_nop)
        SETUP
        .globl SYM(x_nop_at)
SYM(x_nop_at):
        nop
        RESTORE

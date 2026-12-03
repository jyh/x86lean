/* hwprobe/align_ops.S — D457, set AS: the 16-byte #GP of legacy SSE memory forms, on silicon. GENERATED ONCE by hand
   from the table in hwprobe/align_probe.c's header; the census reads the line after each AT(...) label as a probed shape.

   C signature: void x_<name>_u(struct aio *p) / x_<name>_a(struct aio *p), with
       struct aio { uint64_t r[14]; uint64_t fl; uint8_t x0[16]; }   r = RAX RBX RCX RDX RSI RDI R8 R9 R10 R11 R12 R13 R14 R15
                                                                     (offsets 0..104), fl = RFLAGS (112), x0 = XMM0 (120)
   Each saves the callee-saved registers, loads RFLAGS, the fourteen registers and XMM0 from `p` (RDI last: it holds `p`),
   and executes ONE memory form with RBX set by the caller to a 16-byte-aligned buffer: `_u` at 0x8(%rbx) (unaligned, at
   its AT label), `_a` at 0x10(%rbx) (aligned, the twin; its label is written without AT(...), so the census never reads
   it). ⚠️ The setup macro is SETUP, never LOAD (D444: the census reads the line after a LOAD as a probed form).
   If the instruction faults, the caller's SA_SIGINFO handler reads the context and siglongjmps out, which restores the
   callee-saved registers; if it completes, the function restores them itself and returns. */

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
        movdqu 120(%rdi), %xmm0;  \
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

FN(x_addps_u)
        SETUP
AT(x_addps_u_at)
        addps 0x8(%rbx), %xmm0
        RESTORE

FN(x_addps_a)
        SETUP
        .globl SYM(x_addps_a_at)
SYM(x_addps_a_at):
        addps 0x10(%rbx), %xmm0
        RESTORE

FN(x_addpd_u)
        SETUP
AT(x_addpd_u_at)
        addpd 0x8(%rbx), %xmm0
        RESTORE

FN(x_addpd_a)
        SETUP
        .globl SYM(x_addpd_a_at)
SYM(x_addpd_a_at):
        addpd 0x10(%rbx), %xmm0
        RESTORE

FN(x_sqrtps_u)
        SETUP
AT(x_sqrtps_u_at)
        sqrtps 0x8(%rbx), %xmm0
        RESTORE

FN(x_sqrtps_a)
        SETUP
        .globl SYM(x_sqrtps_a_at)
SYM(x_sqrtps_a_at):
        sqrtps 0x10(%rbx), %xmm0
        RESTORE

FN(x_cvtpd2ps_u)
        SETUP
AT(x_cvtpd2ps_u_at)
        cvtpd2ps 0x8(%rbx), %xmm0
        RESTORE

FN(x_cvtpd2ps_a)
        SETUP
        .globl SYM(x_cvtpd2ps_a_at)
SYM(x_cvtpd2ps_a_at):
        cvtpd2ps 0x10(%rbx), %xmm0
        RESTORE

FN(x_cmpps_u)
        SETUP
AT(x_cmpps_u_at)
        cmpps $0x0, 0x8(%rbx), %xmm0
        RESTORE

FN(x_cmpps_a)
        SETUP
        .globl SYM(x_cmpps_a_at)
SYM(x_cmpps_a_at):
        cmpps $0x0, 0x10(%rbx), %xmm0
        RESTORE

FN(x_cvtdq2ps_u)
        SETUP
AT(x_cvtdq2ps_u_at)
        cvtdq2ps 0x8(%rbx), %xmm0
        RESTORE

FN(x_cvtdq2ps_a)
        SETUP
        .globl SYM(x_cvtdq2ps_a_at)
SYM(x_cvtdq2ps_a_at):
        cvtdq2ps 0x10(%rbx), %xmm0
        RESTORE

FN(x_cvttpd2dq_u)
        SETUP
AT(x_cvttpd2dq_u_at)
        cvttpd2dq 0x8(%rbx), %xmm0
        RESTORE

FN(x_cvttpd2dq_a)
        SETUP
        .globl SYM(x_cvttpd2dq_a_at)
SYM(x_cvttpd2dq_a_at):
        cvttpd2dq 0x10(%rbx), %xmm0
        RESTORE

FN(x_shufps_u)
        SETUP
AT(x_shufps_u_at)
        shufps $0x0, 0x8(%rbx), %xmm0
        RESTORE

FN(x_shufps_a)
        SETUP
        .globl SYM(x_shufps_a_at)
SYM(x_shufps_a_at):
        shufps $0x0, 0x10(%rbx), %xmm0
        RESTORE

FN(x_shufpd_u)
        SETUP
AT(x_shufpd_u_at)
        shufpd $0x0, 0x8(%rbx), %xmm0
        RESTORE

FN(x_shufpd_a)
        SETUP
        .globl SYM(x_shufpd_a_at)
SYM(x_shufpd_a_at):
        shufpd $0x0, 0x10(%rbx), %xmm0
        RESTORE

FN(x_pabsb_u)
        SETUP
AT(x_pabsb_u_at)
        pabsb 0x8(%rbx), %xmm0
        RESTORE

FN(x_pabsb_a)
        SETUP
        .globl SYM(x_pabsb_a_at)
SYM(x_pabsb_a_at):
        pabsb 0x10(%rbx), %xmm0
        RESTORE

FN(x_movntdqa_u)
        SETUP
AT(x_movntdqa_u_at)
        movntdqa 0x8(%rbx), %xmm0
        RESTORE

FN(x_movntdqa_a)
        SETUP
        .globl SYM(x_movntdqa_a_at)
SYM(x_movntdqa_a_at):
        movntdqa 0x10(%rbx), %xmm0
        RESTORE

FN(x_movdqu_u)
        SETUP
AT(x_movdqu_u_at)
        movdqu 0x8(%rbx), %xmm0
        RESTORE

FN(x_cvtps2pd_u)
        SETUP
AT(x_cvtps2pd_u_at)
        cvtps2pd 0x8(%rbx), %xmm0
        RESTORE

FN(x_cmpss_u)
        SETUP
AT(x_cmpss_u_at)
        cmpss $0x0, 0x8(%rbx), %xmm0
        RESTORE

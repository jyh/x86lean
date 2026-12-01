/* hwprobe/simdd_ops.S — D414: set D of `mk_simda_rows.py` (D411 §1's part C: PMINUB PMAXUB PMINUW PMAXUW PMINSD
   PMAXSD PMINUD PMAXUD PSIGNB PSIGNW PSIGND), one function per form, the same frame as D335's simda_ops.S, so
   `simda_probe.c` runs it unchanged against `simdd_rows.h` and refuses the run unless the bytes at each `_at` label
   are the ones `mk_simda_rows.py --set-d` declares. Bytes in the comments are clang -arch x86_64's.

   C signature: void v_X(struct sio *p), with
       struct sio { uint64_t a[2], b[2], r[2], s[2], f, fo; }   offsets 0 16 32 48 64 72, the struct 16-byte aligned
   On entry to the instruction under test:
       XMM0 = a  (DEST, all 128 bits)          XMM1 = b  (the register source, all 128 bits)
       RBX  = &p->b  (the m128 source: 16-byte aligned, holding the same b — a legacy-SSE m128 must be, #GP otherwise)
       RFLAGS = the process's RFLAGS with its six arithmetic bits (0x8d5) replaced by f's
   On exit: r = XMM0, s = XMM1, fo = RFLAGS, read immediately after the instruction; the probe also re-reads p->b, so
   a write to the memory source would be seen. RBX is callee-saved and restored. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                     \
        pushq %rbx;             \
        movq %rdi, %r11;        \
        movdqu 0(%r11), %xmm0;  \
        movdqu 16(%r11), %xmm1; \
        leaq 16(%r11), %rbx;    \
        pushfq;                 \
        popq %r10;              \
        andq $-0x8d6, %r10;     \
        movq 64(%r11), %rsi;    \
        andq $0x8d5, %rsi;      \
        orq %rsi, %r10;         \
        pushq %r10;             \
        popfq

#define POST                    \
        pushfq;                 \
        popq %r10;              \
        movq %r10, 72(%r11);    \
        movdqu %xmm0, 32(%r11); \
        movdqu %xmm1, 48(%r11); \
        popq %rbx;              \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

FN(v_pminub_xx)
        PRE
AT(v_pminub_xx_at)
        pminub %xmm1, %xmm0         /* 66 0f da c1 */
        POST

FN(v_pminub_xm)
        PRE
AT(v_pminub_xm_at)
        pminub (%rbx), %xmm0        /* 66 0f da 03 */
        POST

FN(v_pmaxub_xx)
        PRE
AT(v_pmaxub_xx_at)
        pmaxub %xmm1, %xmm0         /* 66 0f de c1 */
        POST

FN(v_pmaxub_xm)
        PRE
AT(v_pmaxub_xm_at)
        pmaxub (%rbx), %xmm0        /* 66 0f de 03 */
        POST

FN(v_pminuw_xx)
        PRE
AT(v_pminuw_xx_at)
        pminuw %xmm1, %xmm0         /* 66 0f 38 3a c1 */
        POST

FN(v_pminuw_xm)
        PRE
AT(v_pminuw_xm_at)
        pminuw (%rbx), %xmm0        /* 66 0f 38 3a 03 */
        POST

FN(v_pmaxuw_xx)
        PRE
AT(v_pmaxuw_xx_at)
        pmaxuw %xmm1, %xmm0         /* 66 0f 38 3e c1 */
        POST

FN(v_pmaxuw_xm)
        PRE
AT(v_pmaxuw_xm_at)
        pmaxuw (%rbx), %xmm0        /* 66 0f 38 3e 03 */
        POST

FN(v_pminsd_xx)
        PRE
AT(v_pminsd_xx_at)
        pminsd %xmm1, %xmm0         /* 66 0f 38 39 c1 */
        POST

FN(v_pminsd_xm)
        PRE
AT(v_pminsd_xm_at)
        pminsd (%rbx), %xmm0        /* 66 0f 38 39 03 */
        POST

FN(v_pmaxsd_xx)
        PRE
AT(v_pmaxsd_xx_at)
        pmaxsd %xmm1, %xmm0         /* 66 0f 38 3d c1 */
        POST

FN(v_pmaxsd_xm)
        PRE
AT(v_pmaxsd_xm_at)
        pmaxsd (%rbx), %xmm0        /* 66 0f 38 3d 03 */
        POST

FN(v_pminud_xx)
        PRE
AT(v_pminud_xx_at)
        pminud %xmm1, %xmm0         /* 66 0f 38 3b c1 */
        POST

FN(v_pminud_xm)
        PRE
AT(v_pminud_xm_at)
        pminud (%rbx), %xmm0        /* 66 0f 38 3b 03 */
        POST

FN(v_pmaxud_xx)
        PRE
AT(v_pmaxud_xx_at)
        pmaxud %xmm1, %xmm0         /* 66 0f 38 3f c1 */
        POST

FN(v_pmaxud_xm)
        PRE
AT(v_pmaxud_xm_at)
        pmaxud (%rbx), %xmm0        /* 66 0f 38 3f 03 */
        POST

FN(v_psignb_xx)
        PRE
AT(v_psignb_xx_at)
        psignb %xmm1, %xmm0         /* 66 0f 38 08 c1 */
        POST

FN(v_psignb_xm)
        PRE
AT(v_psignb_xm_at)
        psignb (%rbx), %xmm0        /* 66 0f 38 08 03 */
        POST

FN(v_psignw_xx)
        PRE
AT(v_psignw_xx_at)
        psignw %xmm1, %xmm0         /* 66 0f 38 09 c1 */
        POST

FN(v_psignw_xm)
        PRE
AT(v_psignw_xm_at)
        psignw (%rbx), %xmm0        /* 66 0f 38 09 03 */
        POST

FN(v_psignd_xx)
        PRE
AT(v_psignd_xx_at)
        psignd %xmm1, %xmm0         /* 66 0f 38 0a c1 */
        POST

FN(v_psignd_xm)
        PRE
AT(v_psignd_xm_at)
        psignd (%rbx), %xmm0        /* 66 0f 38 0a 03 */
        POST

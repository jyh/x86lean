/* hwprobe/simde_ops.S — D419: set E of `mk_simda_rows.py` (D409's five kinds at xmm: PADDSB PADDUSB PADDUSW PSUBSB
   PACKSSWB), one function per form, the same frame as D335's simda_ops.S (copied below unchanged from `simdd_ops.S`), so
   `simda_probe.c` runs it unchanged against `simde_rows.h` and refuses the run unless the bytes at each `_at` label
   are the ones `mk_simda_rows.py --set-e` declares. Bytes in the comments are clang's (`-target
   x86_64-unknown-linux-gnu`, read with `objdump -d`).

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

FN(v_paddsb_xx)
        PRE
AT(v_paddsb_xx_at)
        paddsb %xmm1, %xmm0         /* 66 0f ec c1 */
        POST

FN(v_paddsb_xm)
        PRE
AT(v_paddsb_xm_at)
        paddsb (%rbx), %xmm0        /* 66 0f ec 03 */
        POST

FN(v_paddusb_xx)
        PRE
AT(v_paddusb_xx_at)
        paddusb %xmm1, %xmm0        /* 66 0f dc c1 */
        POST

FN(v_paddusb_xm)
        PRE
AT(v_paddusb_xm_at)
        paddusb (%rbx), %xmm0       /* 66 0f dc 03 */
        POST

FN(v_paddusw_xx)
        PRE
AT(v_paddusw_xx_at)
        paddusw %xmm1, %xmm0        /* 66 0f dd c1 */
        POST

FN(v_paddusw_xm)
        PRE
AT(v_paddusw_xm_at)
        paddusw (%rbx), %xmm0       /* 66 0f dd 03 */
        POST

FN(v_psubsb_xx)
        PRE
AT(v_psubsb_xx_at)
        psubsb %xmm1, %xmm0         /* 66 0f e8 c1 */
        POST

FN(v_psubsb_xm)
        PRE
AT(v_psubsb_xm_at)
        psubsb (%rbx), %xmm0        /* 66 0f e8 03 */
        POST

FN(v_packsswb_xx)
        PRE
AT(v_packsswb_xx_at)
        packsswb %xmm1, %xmm0       /* 66 0f 63 c1 */
        POST

FN(v_packsswb_xm)
        PRE
AT(v_packsswb_xm_at)
        packsswb (%rbx), %xmm0      /* 66 0f 63 03 */
        POST

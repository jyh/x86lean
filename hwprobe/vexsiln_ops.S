/* hwprobe/vexsiln_ops.S — D414: the VEX twins of set D's eleven kinds (vpminub vpmaxub vpminuw vpmaxuw vpminsd vpmaxsd
   vpminud vpmaxud vpsignb vpsignw vpsignd), one function per form and length, in D361's frame (`vexsile_ops.S`, copied
   below unchanged), so `vexsile_probe.c` runs them against `vexsiln_rows.h`: YMM1 = SRC1 (VEX.vvvv), YMM2 = SRC2 (a register form), RBX = &mem[off] (a memory form), YMM3 = DEST.
   `mk_vexsiln_rows.py` declares each function's bytes; the probe refuses the run unless they are the ones assembled. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                       \
        pushq %rbx;               \
        movq %rdi, %r11;          \
        leaq 256(%r11), %rbx;     \
        addq 240(%r11), %rbx;     \
        subq $8, %rsp;            \
        stmxcsr (%rsp);           \
        vmovdqu 0(%r11), %ymm1;   \
        vmovdqu 32(%r11), %ymm2;  \
        vmovdqu 64(%r11), %ymm3;  \
        ldmxcsr 208(%r11);        \
        movq 224(%r11), %rax;     \
        pushfq;                   \
        popq %r10;                \
        andq $-0x8d6, %r10;       \
        movq 192(%r11), %rsi;     \
        andq $0x8d5, %rsi;        \
        orq %rsi, %r10;           \
        pushq %r10;               \
        popfq

#define POST                      \
        pushfq;                   \
        popq %r10;                \
        movq %r10, 200(%r11);     \
        stmxcsr 216(%r11);        \
        movq %rax, 232(%r11);     \
        vmovdqu %ymm1, 96(%r11);  \
        vmovdqu %ymm2, 128(%r11); \
        vmovdqu %ymm3, 160(%r11); \
        ldmxcsr (%rsp);           \
        addq $8, %rsp;            \
        vzeroupper;               \
        popq %rbx;                \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

FN(x_vpminub128_r)
        PRE
AT(x_vpminub128_r_at)
        vpminub %xmm2, %xmm1, %xmm3         /* c5 f1 da da */
        POST

FN(x_vpminub128_m)
        PRE
AT(x_vpminub128_m_at)
        vpminub (%rbx), %xmm1, %xmm3        /* c5 f1 da 1b */
        POST

FN(x_vpminub256_r)
        PRE
AT(x_vpminub256_r_at)
        vpminub %ymm2, %ymm1, %ymm3         /* c5 f5 da da */
        POST

FN(x_vpminub256_m)
        PRE
AT(x_vpminub256_m_at)
        vpminub (%rbx), %ymm1, %ymm3        /* c5 f5 da 1b */
        POST

FN(x_vpmaxub128_r)
        PRE
AT(x_vpmaxub128_r_at)
        vpmaxub %xmm2, %xmm1, %xmm3         /* c5 f1 de da */
        POST

FN(x_vpmaxub128_m)
        PRE
AT(x_vpmaxub128_m_at)
        vpmaxub (%rbx), %xmm1, %xmm3        /* c5 f1 de 1b */
        POST

FN(x_vpmaxub256_r)
        PRE
AT(x_vpmaxub256_r_at)
        vpmaxub %ymm2, %ymm1, %ymm3         /* c5 f5 de da */
        POST

FN(x_vpmaxub256_m)
        PRE
AT(x_vpmaxub256_m_at)
        vpmaxub (%rbx), %ymm1, %ymm3        /* c5 f5 de 1b */
        POST

FN(x_vpminuw128_r)
        PRE
AT(x_vpminuw128_r_at)
        vpminuw %xmm2, %xmm1, %xmm3         /* c4 e2 71 3a da */
        POST

FN(x_vpminuw128_m)
        PRE
AT(x_vpminuw128_m_at)
        vpminuw (%rbx), %xmm1, %xmm3        /* c4 e2 71 3a 1b */
        POST

FN(x_vpminuw256_r)
        PRE
AT(x_vpminuw256_r_at)
        vpminuw %ymm2, %ymm1, %ymm3         /* c4 e2 75 3a da */
        POST

FN(x_vpminuw256_m)
        PRE
AT(x_vpminuw256_m_at)
        vpminuw (%rbx), %ymm1, %ymm3        /* c4 e2 75 3a 1b */
        POST

FN(x_vpmaxuw128_r)
        PRE
AT(x_vpmaxuw128_r_at)
        vpmaxuw %xmm2, %xmm1, %xmm3         /* c4 e2 71 3e da */
        POST

FN(x_vpmaxuw128_m)
        PRE
AT(x_vpmaxuw128_m_at)
        vpmaxuw (%rbx), %xmm1, %xmm3        /* c4 e2 71 3e 1b */
        POST

FN(x_vpmaxuw256_r)
        PRE
AT(x_vpmaxuw256_r_at)
        vpmaxuw %ymm2, %ymm1, %ymm3         /* c4 e2 75 3e da */
        POST

FN(x_vpmaxuw256_m)
        PRE
AT(x_vpmaxuw256_m_at)
        vpmaxuw (%rbx), %ymm1, %ymm3        /* c4 e2 75 3e 1b */
        POST

FN(x_vpminsd128_r)
        PRE
AT(x_vpminsd128_r_at)
        vpminsd %xmm2, %xmm1, %xmm3         /* c4 e2 71 39 da */
        POST

FN(x_vpminsd128_m)
        PRE
AT(x_vpminsd128_m_at)
        vpminsd (%rbx), %xmm1, %xmm3        /* c4 e2 71 39 1b */
        POST

FN(x_vpminsd256_r)
        PRE
AT(x_vpminsd256_r_at)
        vpminsd %ymm2, %ymm1, %ymm3         /* c4 e2 75 39 da */
        POST

FN(x_vpminsd256_m)
        PRE
AT(x_vpminsd256_m_at)
        vpminsd (%rbx), %ymm1, %ymm3        /* c4 e2 75 39 1b */
        POST

FN(x_vpmaxsd128_r)
        PRE
AT(x_vpmaxsd128_r_at)
        vpmaxsd %xmm2, %xmm1, %xmm3         /* c4 e2 71 3d da */
        POST

FN(x_vpmaxsd128_m)
        PRE
AT(x_vpmaxsd128_m_at)
        vpmaxsd (%rbx), %xmm1, %xmm3        /* c4 e2 71 3d 1b */
        POST

FN(x_vpmaxsd256_r)
        PRE
AT(x_vpmaxsd256_r_at)
        vpmaxsd %ymm2, %ymm1, %ymm3         /* c4 e2 75 3d da */
        POST

FN(x_vpmaxsd256_m)
        PRE
AT(x_vpmaxsd256_m_at)
        vpmaxsd (%rbx), %ymm1, %ymm3        /* c4 e2 75 3d 1b */
        POST

FN(x_vpminud128_r)
        PRE
AT(x_vpminud128_r_at)
        vpminud %xmm2, %xmm1, %xmm3         /* c4 e2 71 3b da */
        POST

FN(x_vpminud128_m)
        PRE
AT(x_vpminud128_m_at)
        vpminud (%rbx), %xmm1, %xmm3        /* c4 e2 71 3b 1b */
        POST

FN(x_vpminud256_r)
        PRE
AT(x_vpminud256_r_at)
        vpminud %ymm2, %ymm1, %ymm3         /* c4 e2 75 3b da */
        POST

FN(x_vpminud256_m)
        PRE
AT(x_vpminud256_m_at)
        vpminud (%rbx), %ymm1, %ymm3        /* c4 e2 75 3b 1b */
        POST

FN(x_vpmaxud128_r)
        PRE
AT(x_vpmaxud128_r_at)
        vpmaxud %xmm2, %xmm1, %xmm3         /* c4 e2 71 3f da */
        POST

FN(x_vpmaxud128_m)
        PRE
AT(x_vpmaxud128_m_at)
        vpmaxud (%rbx), %xmm1, %xmm3        /* c4 e2 71 3f 1b */
        POST

FN(x_vpmaxud256_r)
        PRE
AT(x_vpmaxud256_r_at)
        vpmaxud %ymm2, %ymm1, %ymm3         /* c4 e2 75 3f da */
        POST

FN(x_vpmaxud256_m)
        PRE
AT(x_vpmaxud256_m_at)
        vpmaxud (%rbx), %ymm1, %ymm3        /* c4 e2 75 3f 1b */
        POST

FN(x_vpsignb128_r)
        PRE
AT(x_vpsignb128_r_at)
        vpsignb %xmm2, %xmm1, %xmm3         /* c4 e2 71 08 da */
        POST

FN(x_vpsignb128_m)
        PRE
AT(x_vpsignb128_m_at)
        vpsignb (%rbx), %xmm1, %xmm3        /* c4 e2 71 08 1b */
        POST

FN(x_vpsignb256_r)
        PRE
AT(x_vpsignb256_r_at)
        vpsignb %ymm2, %ymm1, %ymm3         /* c4 e2 75 08 da */
        POST

FN(x_vpsignb256_m)
        PRE
AT(x_vpsignb256_m_at)
        vpsignb (%rbx), %ymm1, %ymm3        /* c4 e2 75 08 1b */
        POST

FN(x_vpsignw128_r)
        PRE
AT(x_vpsignw128_r_at)
        vpsignw %xmm2, %xmm1, %xmm3         /* c4 e2 71 09 da */
        POST

FN(x_vpsignw128_m)
        PRE
AT(x_vpsignw128_m_at)
        vpsignw (%rbx), %xmm1, %xmm3        /* c4 e2 71 09 1b */
        POST

FN(x_vpsignw256_r)
        PRE
AT(x_vpsignw256_r_at)
        vpsignw %ymm2, %ymm1, %ymm3         /* c4 e2 75 09 da */
        POST

FN(x_vpsignw256_m)
        PRE
AT(x_vpsignw256_m_at)
        vpsignw (%rbx), %ymm1, %ymm3        /* c4 e2 75 09 1b */
        POST

FN(x_vpsignd128_r)
        PRE
AT(x_vpsignd128_r_at)
        vpsignd %xmm2, %xmm1, %xmm3         /* c4 e2 71 0a da */
        POST

FN(x_vpsignd128_m)
        PRE
AT(x_vpsignd128_m_at)
        vpsignd (%rbx), %xmm1, %xmm3        /* c4 e2 71 0a 1b */
        POST

FN(x_vpsignd256_r)
        PRE
AT(x_vpsignd256_r_at)
        vpsignd %ymm2, %ymm1, %ymm3         /* c4 e2 75 0a da */
        POST

FN(x_vpsignd256_m)
        PRE
AT(x_vpsignd256_m_at)
        vpsignd (%rbx), %ymm1, %ymm3        /* c4 e2 75 0a 1b */
        POST

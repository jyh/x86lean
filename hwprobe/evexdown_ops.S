/* hwprobe/evexdown_ops.S — D532 set BJ (Z3-C7): the EVEX down-converts in set AT's frame (evexmov_probe.c):
   ZMM1-3 and ZMM17-19 seeded from the frame and read back, RBX = an address in the probe's buffer. GENERATED
   by `mk_evexdown_rows.py --asm`; its selftest refuses a committed copy that differs, and the probe refuses the
   run unless each function's bytes are the ones the generator declares. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                             \
        pushq %rbx;                     \
        movq %rsi, %rbx;                \
        vmovdqu64 0(%rdi), %zmm1;       \
        vmovdqu64 64(%rdi), %zmm2;      \
        vmovdqu64 128(%rdi), %zmm3;     \
        vmovdqu64 192(%rdi), %zmm17;    \
        vmovdqu64 256(%rdi), %zmm18;    \
        vmovdqu64 320(%rdi), %zmm19;    \
        pushfq;                         \
        popq %r10;                      \
        andq $-0x8d6, %r10;             \
        movq 768(%rdi), %rcx;           \
        andq $0x8d5, %rcx;              \
        orq %rcx, %r10;                 \
        pushq %r10;                     \
        popfq

#define POST                            \
        pushfq;                         \
        popq %r10;                      \
        movq %r10, 776(%rdi);           \
        vmovdqu64 %zmm1, 384(%rdi);     \
        vmovdqu64 %zmm2, 448(%rdi);     \
        vmovdqu64 %zmm3, 512(%rdi);     \
        vmovdqu64 %zmm17, 576(%rdi);    \
        vmovdqu64 %zmm18, 640(%rdi);    \
        vmovdqu64 %zmm19, 704(%rdi);    \
        vzeroupper;                     \
        popq %rbx;                      \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

FN(l_vpmovwb_x_r_2_1)
        PRE
AT(l_vpmovwb_x_r_2_1_at)
        vpmovwb %xmm1, %xmm2                        /* 62 f2 7e 08 30 ca */
        POST

FN(l_vpmovwb_x_r_18_17)
        PRE
AT(l_vpmovwb_x_r_18_17_at)
        vpmovwb %xmm17, %xmm18                      /* 62 a2 7e 08 30 ca */
        POST

FN(l_vpmovwb_x_r_2_17)
        PRE
AT(l_vpmovwb_x_r_2_17_at)
        vpmovwb %xmm17, %xmm2                       /* 62 e2 7e 08 30 ca */
        POST

FN(l_vpmovwb_x_r_18_1)
        PRE
AT(l_vpmovwb_x_r_18_1_at)
        vpmovwb %xmm1, %xmm18                       /* 62 b2 7e 08 30 ca */
        POST

FN(l_vpmovwb_x_s_1)
        PRE
AT(l_vpmovwb_x_s_1_at)
        vpmovwb %xmm1, (%rbx)                       /* 62 f2 7e 08 30 0b */
        POST

FN(l_vpmovwb_x_s_17)
        PRE
AT(l_vpmovwb_x_s_17_at)
        vpmovwb %xmm17, (%rbx)                      /* 62 e2 7e 08 30 0b */
        POST

FN(l_vpmovwb_y_r_2_1)
        PRE
AT(l_vpmovwb_y_r_2_1_at)
        vpmovwb %ymm1, %xmm2                        /* 62 f2 7e 28 30 ca */
        POST

FN(l_vpmovwb_y_r_18_17)
        PRE
AT(l_vpmovwb_y_r_18_17_at)
        vpmovwb %ymm17, %xmm18                      /* 62 a2 7e 28 30 ca */
        POST

FN(l_vpmovwb_y_r_2_17)
        PRE
AT(l_vpmovwb_y_r_2_17_at)
        vpmovwb %ymm17, %xmm2                       /* 62 e2 7e 28 30 ca */
        POST

FN(l_vpmovwb_y_r_18_1)
        PRE
AT(l_vpmovwb_y_r_18_1_at)
        vpmovwb %ymm1, %xmm18                       /* 62 b2 7e 28 30 ca */
        POST

FN(l_vpmovwb_y_s_1)
        PRE
AT(l_vpmovwb_y_s_1_at)
        vpmovwb %ymm1, (%rbx)                       /* 62 f2 7e 28 30 0b */
        POST

FN(l_vpmovwb_y_s_17)
        PRE
AT(l_vpmovwb_y_s_17_at)
        vpmovwb %ymm17, (%rbx)                      /* 62 e2 7e 28 30 0b */
        POST

FN(l_vpmovwb_z_r_2_1)
        PRE
AT(l_vpmovwb_z_r_2_1_at)
        vpmovwb %zmm1, %ymm2                        /* 62 f2 7e 48 30 ca */
        POST

FN(l_vpmovwb_z_r_18_17)
        PRE
AT(l_vpmovwb_z_r_18_17_at)
        vpmovwb %zmm17, %ymm18                      /* 62 a2 7e 48 30 ca */
        POST

FN(l_vpmovwb_z_r_2_17)
        PRE
AT(l_vpmovwb_z_r_2_17_at)
        vpmovwb %zmm17, %ymm2                       /* 62 e2 7e 48 30 ca */
        POST

FN(l_vpmovwb_z_r_18_1)
        PRE
AT(l_vpmovwb_z_r_18_1_at)
        vpmovwb %zmm1, %ymm18                       /* 62 b2 7e 48 30 ca */
        POST

FN(l_vpmovwb_z_s_1)
        PRE
AT(l_vpmovwb_z_s_1_at)
        vpmovwb %zmm1, (%rbx)                       /* 62 f2 7e 48 30 0b */
        POST

FN(l_vpmovwb_z_s_17)
        PRE
AT(l_vpmovwb_z_s_17_at)
        vpmovwb %zmm17, (%rbx)                      /* 62 e2 7e 48 30 0b */
        POST

FN(l_vpmovdb_x_r_2_1)
        PRE
AT(l_vpmovdb_x_r_2_1_at)
        vpmovdb %xmm1, %xmm2                        /* 62 f2 7e 08 31 ca */
        POST

FN(l_vpmovdb_x_r_18_17)
        PRE
AT(l_vpmovdb_x_r_18_17_at)
        vpmovdb %xmm17, %xmm18                      /* 62 a2 7e 08 31 ca */
        POST

FN(l_vpmovdb_x_r_2_17)
        PRE
AT(l_vpmovdb_x_r_2_17_at)
        vpmovdb %xmm17, %xmm2                       /* 62 e2 7e 08 31 ca */
        POST

FN(l_vpmovdb_x_r_18_1)
        PRE
AT(l_vpmovdb_x_r_18_1_at)
        vpmovdb %xmm1, %xmm18                       /* 62 b2 7e 08 31 ca */
        POST

FN(l_vpmovdb_x_s_1)
        PRE
AT(l_vpmovdb_x_s_1_at)
        vpmovdb %xmm1, (%rbx)                       /* 62 f2 7e 08 31 0b */
        POST

FN(l_vpmovdb_x_s_17)
        PRE
AT(l_vpmovdb_x_s_17_at)
        vpmovdb %xmm17, (%rbx)                      /* 62 e2 7e 08 31 0b */
        POST

FN(l_vpmovdb_y_r_2_1)
        PRE
AT(l_vpmovdb_y_r_2_1_at)
        vpmovdb %ymm1, %xmm2                        /* 62 f2 7e 28 31 ca */
        POST

FN(l_vpmovdb_y_r_18_17)
        PRE
AT(l_vpmovdb_y_r_18_17_at)
        vpmovdb %ymm17, %xmm18                      /* 62 a2 7e 28 31 ca */
        POST

FN(l_vpmovdb_y_r_2_17)
        PRE
AT(l_vpmovdb_y_r_2_17_at)
        vpmovdb %ymm17, %xmm2                       /* 62 e2 7e 28 31 ca */
        POST

FN(l_vpmovdb_y_r_18_1)
        PRE
AT(l_vpmovdb_y_r_18_1_at)
        vpmovdb %ymm1, %xmm18                       /* 62 b2 7e 28 31 ca */
        POST

FN(l_vpmovdb_y_s_1)
        PRE
AT(l_vpmovdb_y_s_1_at)
        vpmovdb %ymm1, (%rbx)                       /* 62 f2 7e 28 31 0b */
        POST

FN(l_vpmovdb_y_s_17)
        PRE
AT(l_vpmovdb_y_s_17_at)
        vpmovdb %ymm17, (%rbx)                      /* 62 e2 7e 28 31 0b */
        POST

FN(l_vpmovdb_z_r_2_1)
        PRE
AT(l_vpmovdb_z_r_2_1_at)
        vpmovdb %zmm1, %xmm2                        /* 62 f2 7e 48 31 ca */
        POST

FN(l_vpmovdb_z_r_18_17)
        PRE
AT(l_vpmovdb_z_r_18_17_at)
        vpmovdb %zmm17, %xmm18                      /* 62 a2 7e 48 31 ca */
        POST

FN(l_vpmovdb_z_r_2_17)
        PRE
AT(l_vpmovdb_z_r_2_17_at)
        vpmovdb %zmm17, %xmm2                       /* 62 e2 7e 48 31 ca */
        POST

FN(l_vpmovdb_z_r_18_1)
        PRE
AT(l_vpmovdb_z_r_18_1_at)
        vpmovdb %zmm1, %xmm18                       /* 62 b2 7e 48 31 ca */
        POST

FN(l_vpmovdb_z_s_1)
        PRE
AT(l_vpmovdb_z_s_1_at)
        vpmovdb %zmm1, (%rbx)                       /* 62 f2 7e 48 31 0b */
        POST

FN(l_vpmovdb_z_s_17)
        PRE
AT(l_vpmovdb_z_s_17_at)
        vpmovdb %zmm17, (%rbx)                      /* 62 e2 7e 48 31 0b */
        POST

FN(l_vpmovqb_x_r_2_1)
        PRE
AT(l_vpmovqb_x_r_2_1_at)
        vpmovqb %xmm1, %xmm2                        /* 62 f2 7e 08 32 ca */
        POST

FN(l_vpmovqb_x_r_18_17)
        PRE
AT(l_vpmovqb_x_r_18_17_at)
        vpmovqb %xmm17, %xmm18                      /* 62 a2 7e 08 32 ca */
        POST

FN(l_vpmovqb_x_r_2_17)
        PRE
AT(l_vpmovqb_x_r_2_17_at)
        vpmovqb %xmm17, %xmm2                       /* 62 e2 7e 08 32 ca */
        POST

FN(l_vpmovqb_x_r_18_1)
        PRE
AT(l_vpmovqb_x_r_18_1_at)
        vpmovqb %xmm1, %xmm18                       /* 62 b2 7e 08 32 ca */
        POST

FN(l_vpmovqb_x_s_1)
        PRE
AT(l_vpmovqb_x_s_1_at)
        vpmovqb %xmm1, (%rbx)                       /* 62 f2 7e 08 32 0b */
        POST

FN(l_vpmovqb_x_s_17)
        PRE
AT(l_vpmovqb_x_s_17_at)
        vpmovqb %xmm17, (%rbx)                      /* 62 e2 7e 08 32 0b */
        POST

FN(l_vpmovqb_y_r_2_1)
        PRE
AT(l_vpmovqb_y_r_2_1_at)
        vpmovqb %ymm1, %xmm2                        /* 62 f2 7e 28 32 ca */
        POST

FN(l_vpmovqb_y_r_18_17)
        PRE
AT(l_vpmovqb_y_r_18_17_at)
        vpmovqb %ymm17, %xmm18                      /* 62 a2 7e 28 32 ca */
        POST

FN(l_vpmovqb_y_r_2_17)
        PRE
AT(l_vpmovqb_y_r_2_17_at)
        vpmovqb %ymm17, %xmm2                       /* 62 e2 7e 28 32 ca */
        POST

FN(l_vpmovqb_y_r_18_1)
        PRE
AT(l_vpmovqb_y_r_18_1_at)
        vpmovqb %ymm1, %xmm18                       /* 62 b2 7e 28 32 ca */
        POST

FN(l_vpmovqb_y_s_1)
        PRE
AT(l_vpmovqb_y_s_1_at)
        vpmovqb %ymm1, (%rbx)                       /* 62 f2 7e 28 32 0b */
        POST

FN(l_vpmovqb_y_s_17)
        PRE
AT(l_vpmovqb_y_s_17_at)
        vpmovqb %ymm17, (%rbx)                      /* 62 e2 7e 28 32 0b */
        POST

FN(l_vpmovqb_z_r_2_1)
        PRE
AT(l_vpmovqb_z_r_2_1_at)
        vpmovqb %zmm1, %xmm2                        /* 62 f2 7e 48 32 ca */
        POST

FN(l_vpmovqb_z_r_18_17)
        PRE
AT(l_vpmovqb_z_r_18_17_at)
        vpmovqb %zmm17, %xmm18                      /* 62 a2 7e 48 32 ca */
        POST

FN(l_vpmovqb_z_r_2_17)
        PRE
AT(l_vpmovqb_z_r_2_17_at)
        vpmovqb %zmm17, %xmm2                       /* 62 e2 7e 48 32 ca */
        POST

FN(l_vpmovqb_z_r_18_1)
        PRE
AT(l_vpmovqb_z_r_18_1_at)
        vpmovqb %zmm1, %xmm18                       /* 62 b2 7e 48 32 ca */
        POST

FN(l_vpmovqb_z_s_1)
        PRE
AT(l_vpmovqb_z_s_1_at)
        vpmovqb %zmm1, (%rbx)                       /* 62 f2 7e 48 32 0b */
        POST

FN(l_vpmovqb_z_s_17)
        PRE
AT(l_vpmovqb_z_s_17_at)
        vpmovqb %zmm17, (%rbx)                      /* 62 e2 7e 48 32 0b */
        POST

FN(l_vpmovdw_x_r_2_1)
        PRE
AT(l_vpmovdw_x_r_2_1_at)
        vpmovdw %xmm1, %xmm2                        /* 62 f2 7e 08 33 ca */
        POST

FN(l_vpmovdw_x_r_18_17)
        PRE
AT(l_vpmovdw_x_r_18_17_at)
        vpmovdw %xmm17, %xmm18                      /* 62 a2 7e 08 33 ca */
        POST

FN(l_vpmovdw_x_r_2_17)
        PRE
AT(l_vpmovdw_x_r_2_17_at)
        vpmovdw %xmm17, %xmm2                       /* 62 e2 7e 08 33 ca */
        POST

FN(l_vpmovdw_x_r_18_1)
        PRE
AT(l_vpmovdw_x_r_18_1_at)
        vpmovdw %xmm1, %xmm18                       /* 62 b2 7e 08 33 ca */
        POST

FN(l_vpmovdw_x_s_1)
        PRE
AT(l_vpmovdw_x_s_1_at)
        vpmovdw %xmm1, (%rbx)                       /* 62 f2 7e 08 33 0b */
        POST

FN(l_vpmovdw_x_s_17)
        PRE
AT(l_vpmovdw_x_s_17_at)
        vpmovdw %xmm17, (%rbx)                      /* 62 e2 7e 08 33 0b */
        POST

FN(l_vpmovdw_y_r_2_1)
        PRE
AT(l_vpmovdw_y_r_2_1_at)
        vpmovdw %ymm1, %xmm2                        /* 62 f2 7e 28 33 ca */
        POST

FN(l_vpmovdw_y_r_18_17)
        PRE
AT(l_vpmovdw_y_r_18_17_at)
        vpmovdw %ymm17, %xmm18                      /* 62 a2 7e 28 33 ca */
        POST

FN(l_vpmovdw_y_r_2_17)
        PRE
AT(l_vpmovdw_y_r_2_17_at)
        vpmovdw %ymm17, %xmm2                       /* 62 e2 7e 28 33 ca */
        POST

FN(l_vpmovdw_y_r_18_1)
        PRE
AT(l_vpmovdw_y_r_18_1_at)
        vpmovdw %ymm1, %xmm18                       /* 62 b2 7e 28 33 ca */
        POST

FN(l_vpmovdw_y_s_1)
        PRE
AT(l_vpmovdw_y_s_1_at)
        vpmovdw %ymm1, (%rbx)                       /* 62 f2 7e 28 33 0b */
        POST

FN(l_vpmovdw_y_s_17)
        PRE
AT(l_vpmovdw_y_s_17_at)
        vpmovdw %ymm17, (%rbx)                      /* 62 e2 7e 28 33 0b */
        POST

FN(l_vpmovdw_z_r_2_1)
        PRE
AT(l_vpmovdw_z_r_2_1_at)
        vpmovdw %zmm1, %ymm2                        /* 62 f2 7e 48 33 ca */
        POST

FN(l_vpmovdw_z_r_18_17)
        PRE
AT(l_vpmovdw_z_r_18_17_at)
        vpmovdw %zmm17, %ymm18                      /* 62 a2 7e 48 33 ca */
        POST

FN(l_vpmovdw_z_r_2_17)
        PRE
AT(l_vpmovdw_z_r_2_17_at)
        vpmovdw %zmm17, %ymm2                       /* 62 e2 7e 48 33 ca */
        POST

FN(l_vpmovdw_z_r_18_1)
        PRE
AT(l_vpmovdw_z_r_18_1_at)
        vpmovdw %zmm1, %ymm18                       /* 62 b2 7e 48 33 ca */
        POST

FN(l_vpmovdw_z_s_1)
        PRE
AT(l_vpmovdw_z_s_1_at)
        vpmovdw %zmm1, (%rbx)                       /* 62 f2 7e 48 33 0b */
        POST

FN(l_vpmovdw_z_s_17)
        PRE
AT(l_vpmovdw_z_s_17_at)
        vpmovdw %zmm17, (%rbx)                      /* 62 e2 7e 48 33 0b */
        POST

FN(l_vpmovqw_x_r_2_1)
        PRE
AT(l_vpmovqw_x_r_2_1_at)
        vpmovqw %xmm1, %xmm2                        /* 62 f2 7e 08 34 ca */
        POST

FN(l_vpmovqw_x_r_18_17)
        PRE
AT(l_vpmovqw_x_r_18_17_at)
        vpmovqw %xmm17, %xmm18                      /* 62 a2 7e 08 34 ca */
        POST

FN(l_vpmovqw_x_r_2_17)
        PRE
AT(l_vpmovqw_x_r_2_17_at)
        vpmovqw %xmm17, %xmm2                       /* 62 e2 7e 08 34 ca */
        POST

FN(l_vpmovqw_x_r_18_1)
        PRE
AT(l_vpmovqw_x_r_18_1_at)
        vpmovqw %xmm1, %xmm18                       /* 62 b2 7e 08 34 ca */
        POST

FN(l_vpmovqw_x_s_1)
        PRE
AT(l_vpmovqw_x_s_1_at)
        vpmovqw %xmm1, (%rbx)                       /* 62 f2 7e 08 34 0b */
        POST

FN(l_vpmovqw_x_s_17)
        PRE
AT(l_vpmovqw_x_s_17_at)
        vpmovqw %xmm17, (%rbx)                      /* 62 e2 7e 08 34 0b */
        POST

FN(l_vpmovqw_y_r_2_1)
        PRE
AT(l_vpmovqw_y_r_2_1_at)
        vpmovqw %ymm1, %xmm2                        /* 62 f2 7e 28 34 ca */
        POST

FN(l_vpmovqw_y_r_18_17)
        PRE
AT(l_vpmovqw_y_r_18_17_at)
        vpmovqw %ymm17, %xmm18                      /* 62 a2 7e 28 34 ca */
        POST

FN(l_vpmovqw_y_r_2_17)
        PRE
AT(l_vpmovqw_y_r_2_17_at)
        vpmovqw %ymm17, %xmm2                       /* 62 e2 7e 28 34 ca */
        POST

FN(l_vpmovqw_y_r_18_1)
        PRE
AT(l_vpmovqw_y_r_18_1_at)
        vpmovqw %ymm1, %xmm18                       /* 62 b2 7e 28 34 ca */
        POST

FN(l_vpmovqw_y_s_1)
        PRE
AT(l_vpmovqw_y_s_1_at)
        vpmovqw %ymm1, (%rbx)                       /* 62 f2 7e 28 34 0b */
        POST

FN(l_vpmovqw_y_s_17)
        PRE
AT(l_vpmovqw_y_s_17_at)
        vpmovqw %ymm17, (%rbx)                      /* 62 e2 7e 28 34 0b */
        POST

FN(l_vpmovqw_z_r_2_1)
        PRE
AT(l_vpmovqw_z_r_2_1_at)
        vpmovqw %zmm1, %xmm2                        /* 62 f2 7e 48 34 ca */
        POST

FN(l_vpmovqw_z_r_18_17)
        PRE
AT(l_vpmovqw_z_r_18_17_at)
        vpmovqw %zmm17, %xmm18                      /* 62 a2 7e 48 34 ca */
        POST

FN(l_vpmovqw_z_r_2_17)
        PRE
AT(l_vpmovqw_z_r_2_17_at)
        vpmovqw %zmm17, %xmm2                       /* 62 e2 7e 48 34 ca */
        POST

FN(l_vpmovqw_z_r_18_1)
        PRE
AT(l_vpmovqw_z_r_18_1_at)
        vpmovqw %zmm1, %xmm18                       /* 62 b2 7e 48 34 ca */
        POST

FN(l_vpmovqw_z_s_1)
        PRE
AT(l_vpmovqw_z_s_1_at)
        vpmovqw %zmm1, (%rbx)                       /* 62 f2 7e 48 34 0b */
        POST

FN(l_vpmovqw_z_s_17)
        PRE
AT(l_vpmovqw_z_s_17_at)
        vpmovqw %zmm17, (%rbx)                      /* 62 e2 7e 48 34 0b */
        POST

FN(l_vpmovqd_x_r_2_1)
        PRE
AT(l_vpmovqd_x_r_2_1_at)
        vpmovqd %xmm1, %xmm2                        /* 62 f2 7e 08 35 ca */
        POST

FN(l_vpmovqd_x_r_18_17)
        PRE
AT(l_vpmovqd_x_r_18_17_at)
        vpmovqd %xmm17, %xmm18                      /* 62 a2 7e 08 35 ca */
        POST

FN(l_vpmovqd_x_r_2_17)
        PRE
AT(l_vpmovqd_x_r_2_17_at)
        vpmovqd %xmm17, %xmm2                       /* 62 e2 7e 08 35 ca */
        POST

FN(l_vpmovqd_x_r_18_1)
        PRE
AT(l_vpmovqd_x_r_18_1_at)
        vpmovqd %xmm1, %xmm18                       /* 62 b2 7e 08 35 ca */
        POST

FN(l_vpmovqd_x_s_1)
        PRE
AT(l_vpmovqd_x_s_1_at)
        vpmovqd %xmm1, (%rbx)                       /* 62 f2 7e 08 35 0b */
        POST

FN(l_vpmovqd_x_s_17)
        PRE
AT(l_vpmovqd_x_s_17_at)
        vpmovqd %xmm17, (%rbx)                      /* 62 e2 7e 08 35 0b */
        POST

FN(l_vpmovqd_y_r_2_1)
        PRE
AT(l_vpmovqd_y_r_2_1_at)
        vpmovqd %ymm1, %xmm2                        /* 62 f2 7e 28 35 ca */
        POST

FN(l_vpmovqd_y_r_18_17)
        PRE
AT(l_vpmovqd_y_r_18_17_at)
        vpmovqd %ymm17, %xmm18                      /* 62 a2 7e 28 35 ca */
        POST

FN(l_vpmovqd_y_r_2_17)
        PRE
AT(l_vpmovqd_y_r_2_17_at)
        vpmovqd %ymm17, %xmm2                       /* 62 e2 7e 28 35 ca */
        POST

FN(l_vpmovqd_y_r_18_1)
        PRE
AT(l_vpmovqd_y_r_18_1_at)
        vpmovqd %ymm1, %xmm18                       /* 62 b2 7e 28 35 ca */
        POST

FN(l_vpmovqd_y_s_1)
        PRE
AT(l_vpmovqd_y_s_1_at)
        vpmovqd %ymm1, (%rbx)                       /* 62 f2 7e 28 35 0b */
        POST

FN(l_vpmovqd_y_s_17)
        PRE
AT(l_vpmovqd_y_s_17_at)
        vpmovqd %ymm17, (%rbx)                      /* 62 e2 7e 28 35 0b */
        POST

FN(l_vpmovqd_z_r_2_1)
        PRE
AT(l_vpmovqd_z_r_2_1_at)
        vpmovqd %zmm1, %ymm2                        /* 62 f2 7e 48 35 ca */
        POST

FN(l_vpmovqd_z_r_18_17)
        PRE
AT(l_vpmovqd_z_r_18_17_at)
        vpmovqd %zmm17, %ymm18                      /* 62 a2 7e 48 35 ca */
        POST

FN(l_vpmovqd_z_r_2_17)
        PRE
AT(l_vpmovqd_z_r_2_17_at)
        vpmovqd %zmm17, %ymm2                       /* 62 e2 7e 48 35 ca */
        POST

FN(l_vpmovqd_z_r_18_1)
        PRE
AT(l_vpmovqd_z_r_18_1_at)
        vpmovqd %zmm1, %ymm18                       /* 62 b2 7e 48 35 ca */
        POST

FN(l_vpmovqd_z_s_1)
        PRE
AT(l_vpmovqd_z_s_1_at)
        vpmovqd %zmm1, (%rbx)                       /* 62 f2 7e 48 35 0b */
        POST

FN(l_vpmovqd_z_s_17)
        PRE
AT(l_vpmovqd_z_s_17_at)
        vpmovqd %zmm17, (%rbx)                      /* 62 e2 7e 48 35 0b */
        POST

FN(l_vpmovswb_x_r_2_1)
        PRE
AT(l_vpmovswb_x_r_2_1_at)
        vpmovswb %xmm1, %xmm2                       /* 62 f2 7e 08 20 ca */
        POST

FN(l_vpmovswb_x_r_18_17)
        PRE
AT(l_vpmovswb_x_r_18_17_at)
        vpmovswb %xmm17, %xmm18                     /* 62 a2 7e 08 20 ca */
        POST

FN(l_vpmovswb_x_r_2_17)
        PRE
AT(l_vpmovswb_x_r_2_17_at)
        vpmovswb %xmm17, %xmm2                      /* 62 e2 7e 08 20 ca */
        POST

FN(l_vpmovswb_x_r_18_1)
        PRE
AT(l_vpmovswb_x_r_18_1_at)
        vpmovswb %xmm1, %xmm18                      /* 62 b2 7e 08 20 ca */
        POST

FN(l_vpmovswb_x_s_1)
        PRE
AT(l_vpmovswb_x_s_1_at)
        vpmovswb %xmm1, (%rbx)                      /* 62 f2 7e 08 20 0b */
        POST

FN(l_vpmovswb_x_s_17)
        PRE
AT(l_vpmovswb_x_s_17_at)
        vpmovswb %xmm17, (%rbx)                     /* 62 e2 7e 08 20 0b */
        POST

FN(l_vpmovswb_y_r_2_1)
        PRE
AT(l_vpmovswb_y_r_2_1_at)
        vpmovswb %ymm1, %xmm2                       /* 62 f2 7e 28 20 ca */
        POST

FN(l_vpmovswb_y_r_18_17)
        PRE
AT(l_vpmovswb_y_r_18_17_at)
        vpmovswb %ymm17, %xmm18                     /* 62 a2 7e 28 20 ca */
        POST

FN(l_vpmovswb_y_r_2_17)
        PRE
AT(l_vpmovswb_y_r_2_17_at)
        vpmovswb %ymm17, %xmm2                      /* 62 e2 7e 28 20 ca */
        POST

FN(l_vpmovswb_y_r_18_1)
        PRE
AT(l_vpmovswb_y_r_18_1_at)
        vpmovswb %ymm1, %xmm18                      /* 62 b2 7e 28 20 ca */
        POST

FN(l_vpmovswb_y_s_1)
        PRE
AT(l_vpmovswb_y_s_1_at)
        vpmovswb %ymm1, (%rbx)                      /* 62 f2 7e 28 20 0b */
        POST

FN(l_vpmovswb_y_s_17)
        PRE
AT(l_vpmovswb_y_s_17_at)
        vpmovswb %ymm17, (%rbx)                     /* 62 e2 7e 28 20 0b */
        POST

FN(l_vpmovswb_z_r_2_1)
        PRE
AT(l_vpmovswb_z_r_2_1_at)
        vpmovswb %zmm1, %ymm2                       /* 62 f2 7e 48 20 ca */
        POST

FN(l_vpmovswb_z_r_18_17)
        PRE
AT(l_vpmovswb_z_r_18_17_at)
        vpmovswb %zmm17, %ymm18                     /* 62 a2 7e 48 20 ca */
        POST

FN(l_vpmovswb_z_r_2_17)
        PRE
AT(l_vpmovswb_z_r_2_17_at)
        vpmovswb %zmm17, %ymm2                      /* 62 e2 7e 48 20 ca */
        POST

FN(l_vpmovswb_z_r_18_1)
        PRE
AT(l_vpmovswb_z_r_18_1_at)
        vpmovswb %zmm1, %ymm18                      /* 62 b2 7e 48 20 ca */
        POST

FN(l_vpmovswb_z_s_1)
        PRE
AT(l_vpmovswb_z_s_1_at)
        vpmovswb %zmm1, (%rbx)                      /* 62 f2 7e 48 20 0b */
        POST

FN(l_vpmovswb_z_s_17)
        PRE
AT(l_vpmovswb_z_s_17_at)
        vpmovswb %zmm17, (%rbx)                     /* 62 e2 7e 48 20 0b */
        POST

FN(l_vpmovsdb_x_r_2_1)
        PRE
AT(l_vpmovsdb_x_r_2_1_at)
        vpmovsdb %xmm1, %xmm2                       /* 62 f2 7e 08 21 ca */
        POST

FN(l_vpmovsdb_x_r_18_17)
        PRE
AT(l_vpmovsdb_x_r_18_17_at)
        vpmovsdb %xmm17, %xmm18                     /* 62 a2 7e 08 21 ca */
        POST

FN(l_vpmovsdb_x_r_2_17)
        PRE
AT(l_vpmovsdb_x_r_2_17_at)
        vpmovsdb %xmm17, %xmm2                      /* 62 e2 7e 08 21 ca */
        POST

FN(l_vpmovsdb_x_r_18_1)
        PRE
AT(l_vpmovsdb_x_r_18_1_at)
        vpmovsdb %xmm1, %xmm18                      /* 62 b2 7e 08 21 ca */
        POST

FN(l_vpmovsdb_x_s_1)
        PRE
AT(l_vpmovsdb_x_s_1_at)
        vpmovsdb %xmm1, (%rbx)                      /* 62 f2 7e 08 21 0b */
        POST

FN(l_vpmovsdb_x_s_17)
        PRE
AT(l_vpmovsdb_x_s_17_at)
        vpmovsdb %xmm17, (%rbx)                     /* 62 e2 7e 08 21 0b */
        POST

FN(l_vpmovsdb_y_r_2_1)
        PRE
AT(l_vpmovsdb_y_r_2_1_at)
        vpmovsdb %ymm1, %xmm2                       /* 62 f2 7e 28 21 ca */
        POST

FN(l_vpmovsdb_y_r_18_17)
        PRE
AT(l_vpmovsdb_y_r_18_17_at)
        vpmovsdb %ymm17, %xmm18                     /* 62 a2 7e 28 21 ca */
        POST

FN(l_vpmovsdb_y_r_2_17)
        PRE
AT(l_vpmovsdb_y_r_2_17_at)
        vpmovsdb %ymm17, %xmm2                      /* 62 e2 7e 28 21 ca */
        POST

FN(l_vpmovsdb_y_r_18_1)
        PRE
AT(l_vpmovsdb_y_r_18_1_at)
        vpmovsdb %ymm1, %xmm18                      /* 62 b2 7e 28 21 ca */
        POST

FN(l_vpmovsdb_y_s_1)
        PRE
AT(l_vpmovsdb_y_s_1_at)
        vpmovsdb %ymm1, (%rbx)                      /* 62 f2 7e 28 21 0b */
        POST

FN(l_vpmovsdb_y_s_17)
        PRE
AT(l_vpmovsdb_y_s_17_at)
        vpmovsdb %ymm17, (%rbx)                     /* 62 e2 7e 28 21 0b */
        POST

FN(l_vpmovsdb_z_r_2_1)
        PRE
AT(l_vpmovsdb_z_r_2_1_at)
        vpmovsdb %zmm1, %xmm2                       /* 62 f2 7e 48 21 ca */
        POST

FN(l_vpmovsdb_z_r_18_17)
        PRE
AT(l_vpmovsdb_z_r_18_17_at)
        vpmovsdb %zmm17, %xmm18                     /* 62 a2 7e 48 21 ca */
        POST

FN(l_vpmovsdb_z_r_2_17)
        PRE
AT(l_vpmovsdb_z_r_2_17_at)
        vpmovsdb %zmm17, %xmm2                      /* 62 e2 7e 48 21 ca */
        POST

FN(l_vpmovsdb_z_r_18_1)
        PRE
AT(l_vpmovsdb_z_r_18_1_at)
        vpmovsdb %zmm1, %xmm18                      /* 62 b2 7e 48 21 ca */
        POST

FN(l_vpmovsdb_z_s_1)
        PRE
AT(l_vpmovsdb_z_s_1_at)
        vpmovsdb %zmm1, (%rbx)                      /* 62 f2 7e 48 21 0b */
        POST

FN(l_vpmovsdb_z_s_17)
        PRE
AT(l_vpmovsdb_z_s_17_at)
        vpmovsdb %zmm17, (%rbx)                     /* 62 e2 7e 48 21 0b */
        POST

FN(l_vpmovsqb_x_r_2_1)
        PRE
AT(l_vpmovsqb_x_r_2_1_at)
        vpmovsqb %xmm1, %xmm2                       /* 62 f2 7e 08 22 ca */
        POST

FN(l_vpmovsqb_x_r_18_17)
        PRE
AT(l_vpmovsqb_x_r_18_17_at)
        vpmovsqb %xmm17, %xmm18                     /* 62 a2 7e 08 22 ca */
        POST

FN(l_vpmovsqb_x_r_2_17)
        PRE
AT(l_vpmovsqb_x_r_2_17_at)
        vpmovsqb %xmm17, %xmm2                      /* 62 e2 7e 08 22 ca */
        POST

FN(l_vpmovsqb_x_r_18_1)
        PRE
AT(l_vpmovsqb_x_r_18_1_at)
        vpmovsqb %xmm1, %xmm18                      /* 62 b2 7e 08 22 ca */
        POST

FN(l_vpmovsqb_x_s_1)
        PRE
AT(l_vpmovsqb_x_s_1_at)
        vpmovsqb %xmm1, (%rbx)                      /* 62 f2 7e 08 22 0b */
        POST

FN(l_vpmovsqb_x_s_17)
        PRE
AT(l_vpmovsqb_x_s_17_at)
        vpmovsqb %xmm17, (%rbx)                     /* 62 e2 7e 08 22 0b */
        POST

FN(l_vpmovsqb_y_r_2_1)
        PRE
AT(l_vpmovsqb_y_r_2_1_at)
        vpmovsqb %ymm1, %xmm2                       /* 62 f2 7e 28 22 ca */
        POST

FN(l_vpmovsqb_y_r_18_17)
        PRE
AT(l_vpmovsqb_y_r_18_17_at)
        vpmovsqb %ymm17, %xmm18                     /* 62 a2 7e 28 22 ca */
        POST

FN(l_vpmovsqb_y_r_2_17)
        PRE
AT(l_vpmovsqb_y_r_2_17_at)
        vpmovsqb %ymm17, %xmm2                      /* 62 e2 7e 28 22 ca */
        POST

FN(l_vpmovsqb_y_r_18_1)
        PRE
AT(l_vpmovsqb_y_r_18_1_at)
        vpmovsqb %ymm1, %xmm18                      /* 62 b2 7e 28 22 ca */
        POST

FN(l_vpmovsqb_y_s_1)
        PRE
AT(l_vpmovsqb_y_s_1_at)
        vpmovsqb %ymm1, (%rbx)                      /* 62 f2 7e 28 22 0b */
        POST

FN(l_vpmovsqb_y_s_17)
        PRE
AT(l_vpmovsqb_y_s_17_at)
        vpmovsqb %ymm17, (%rbx)                     /* 62 e2 7e 28 22 0b */
        POST

FN(l_vpmovsqb_z_r_2_1)
        PRE
AT(l_vpmovsqb_z_r_2_1_at)
        vpmovsqb %zmm1, %xmm2                       /* 62 f2 7e 48 22 ca */
        POST

FN(l_vpmovsqb_z_r_18_17)
        PRE
AT(l_vpmovsqb_z_r_18_17_at)
        vpmovsqb %zmm17, %xmm18                     /* 62 a2 7e 48 22 ca */
        POST

FN(l_vpmovsqb_z_r_2_17)
        PRE
AT(l_vpmovsqb_z_r_2_17_at)
        vpmovsqb %zmm17, %xmm2                      /* 62 e2 7e 48 22 ca */
        POST

FN(l_vpmovsqb_z_r_18_1)
        PRE
AT(l_vpmovsqb_z_r_18_1_at)
        vpmovsqb %zmm1, %xmm18                      /* 62 b2 7e 48 22 ca */
        POST

FN(l_vpmovsqb_z_s_1)
        PRE
AT(l_vpmovsqb_z_s_1_at)
        vpmovsqb %zmm1, (%rbx)                      /* 62 f2 7e 48 22 0b */
        POST

FN(l_vpmovsqb_z_s_17)
        PRE
AT(l_vpmovsqb_z_s_17_at)
        vpmovsqb %zmm17, (%rbx)                     /* 62 e2 7e 48 22 0b */
        POST

FN(l_vpmovsdw_x_r_2_1)
        PRE
AT(l_vpmovsdw_x_r_2_1_at)
        vpmovsdw %xmm1, %xmm2                       /* 62 f2 7e 08 23 ca */
        POST

FN(l_vpmovsdw_x_r_18_17)
        PRE
AT(l_vpmovsdw_x_r_18_17_at)
        vpmovsdw %xmm17, %xmm18                     /* 62 a2 7e 08 23 ca */
        POST

FN(l_vpmovsdw_x_r_2_17)
        PRE
AT(l_vpmovsdw_x_r_2_17_at)
        vpmovsdw %xmm17, %xmm2                      /* 62 e2 7e 08 23 ca */
        POST

FN(l_vpmovsdw_x_r_18_1)
        PRE
AT(l_vpmovsdw_x_r_18_1_at)
        vpmovsdw %xmm1, %xmm18                      /* 62 b2 7e 08 23 ca */
        POST

FN(l_vpmovsdw_x_s_1)
        PRE
AT(l_vpmovsdw_x_s_1_at)
        vpmovsdw %xmm1, (%rbx)                      /* 62 f2 7e 08 23 0b */
        POST

FN(l_vpmovsdw_x_s_17)
        PRE
AT(l_vpmovsdw_x_s_17_at)
        vpmovsdw %xmm17, (%rbx)                     /* 62 e2 7e 08 23 0b */
        POST

FN(l_vpmovsdw_y_r_2_1)
        PRE
AT(l_vpmovsdw_y_r_2_1_at)
        vpmovsdw %ymm1, %xmm2                       /* 62 f2 7e 28 23 ca */
        POST

FN(l_vpmovsdw_y_r_18_17)
        PRE
AT(l_vpmovsdw_y_r_18_17_at)
        vpmovsdw %ymm17, %xmm18                     /* 62 a2 7e 28 23 ca */
        POST

FN(l_vpmovsdw_y_r_2_17)
        PRE
AT(l_vpmovsdw_y_r_2_17_at)
        vpmovsdw %ymm17, %xmm2                      /* 62 e2 7e 28 23 ca */
        POST

FN(l_vpmovsdw_y_r_18_1)
        PRE
AT(l_vpmovsdw_y_r_18_1_at)
        vpmovsdw %ymm1, %xmm18                      /* 62 b2 7e 28 23 ca */
        POST

FN(l_vpmovsdw_y_s_1)
        PRE
AT(l_vpmovsdw_y_s_1_at)
        vpmovsdw %ymm1, (%rbx)                      /* 62 f2 7e 28 23 0b */
        POST

FN(l_vpmovsdw_y_s_17)
        PRE
AT(l_vpmovsdw_y_s_17_at)
        vpmovsdw %ymm17, (%rbx)                     /* 62 e2 7e 28 23 0b */
        POST

FN(l_vpmovsdw_z_r_2_1)
        PRE
AT(l_vpmovsdw_z_r_2_1_at)
        vpmovsdw %zmm1, %ymm2                       /* 62 f2 7e 48 23 ca */
        POST

FN(l_vpmovsdw_z_r_18_17)
        PRE
AT(l_vpmovsdw_z_r_18_17_at)
        vpmovsdw %zmm17, %ymm18                     /* 62 a2 7e 48 23 ca */
        POST

FN(l_vpmovsdw_z_r_2_17)
        PRE
AT(l_vpmovsdw_z_r_2_17_at)
        vpmovsdw %zmm17, %ymm2                      /* 62 e2 7e 48 23 ca */
        POST

FN(l_vpmovsdw_z_r_18_1)
        PRE
AT(l_vpmovsdw_z_r_18_1_at)
        vpmovsdw %zmm1, %ymm18                      /* 62 b2 7e 48 23 ca */
        POST

FN(l_vpmovsdw_z_s_1)
        PRE
AT(l_vpmovsdw_z_s_1_at)
        vpmovsdw %zmm1, (%rbx)                      /* 62 f2 7e 48 23 0b */
        POST

FN(l_vpmovsdw_z_s_17)
        PRE
AT(l_vpmovsdw_z_s_17_at)
        vpmovsdw %zmm17, (%rbx)                     /* 62 e2 7e 48 23 0b */
        POST

FN(l_vpmovsqw_x_r_2_1)
        PRE
AT(l_vpmovsqw_x_r_2_1_at)
        vpmovsqw %xmm1, %xmm2                       /* 62 f2 7e 08 24 ca */
        POST

FN(l_vpmovsqw_x_r_18_17)
        PRE
AT(l_vpmovsqw_x_r_18_17_at)
        vpmovsqw %xmm17, %xmm18                     /* 62 a2 7e 08 24 ca */
        POST

FN(l_vpmovsqw_x_r_2_17)
        PRE
AT(l_vpmovsqw_x_r_2_17_at)
        vpmovsqw %xmm17, %xmm2                      /* 62 e2 7e 08 24 ca */
        POST

FN(l_vpmovsqw_x_r_18_1)
        PRE
AT(l_vpmovsqw_x_r_18_1_at)
        vpmovsqw %xmm1, %xmm18                      /* 62 b2 7e 08 24 ca */
        POST

FN(l_vpmovsqw_x_s_1)
        PRE
AT(l_vpmovsqw_x_s_1_at)
        vpmovsqw %xmm1, (%rbx)                      /* 62 f2 7e 08 24 0b */
        POST

FN(l_vpmovsqw_x_s_17)
        PRE
AT(l_vpmovsqw_x_s_17_at)
        vpmovsqw %xmm17, (%rbx)                     /* 62 e2 7e 08 24 0b */
        POST

FN(l_vpmovsqw_y_r_2_1)
        PRE
AT(l_vpmovsqw_y_r_2_1_at)
        vpmovsqw %ymm1, %xmm2                       /* 62 f2 7e 28 24 ca */
        POST

FN(l_vpmovsqw_y_r_18_17)
        PRE
AT(l_vpmovsqw_y_r_18_17_at)
        vpmovsqw %ymm17, %xmm18                     /* 62 a2 7e 28 24 ca */
        POST

FN(l_vpmovsqw_y_r_2_17)
        PRE
AT(l_vpmovsqw_y_r_2_17_at)
        vpmovsqw %ymm17, %xmm2                      /* 62 e2 7e 28 24 ca */
        POST

FN(l_vpmovsqw_y_r_18_1)
        PRE
AT(l_vpmovsqw_y_r_18_1_at)
        vpmovsqw %ymm1, %xmm18                      /* 62 b2 7e 28 24 ca */
        POST

FN(l_vpmovsqw_y_s_1)
        PRE
AT(l_vpmovsqw_y_s_1_at)
        vpmovsqw %ymm1, (%rbx)                      /* 62 f2 7e 28 24 0b */
        POST

FN(l_vpmovsqw_y_s_17)
        PRE
AT(l_vpmovsqw_y_s_17_at)
        vpmovsqw %ymm17, (%rbx)                     /* 62 e2 7e 28 24 0b */
        POST

FN(l_vpmovsqw_z_r_2_1)
        PRE
AT(l_vpmovsqw_z_r_2_1_at)
        vpmovsqw %zmm1, %xmm2                       /* 62 f2 7e 48 24 ca */
        POST

FN(l_vpmovsqw_z_r_18_17)
        PRE
AT(l_vpmovsqw_z_r_18_17_at)
        vpmovsqw %zmm17, %xmm18                     /* 62 a2 7e 48 24 ca */
        POST

FN(l_vpmovsqw_z_r_2_17)
        PRE
AT(l_vpmovsqw_z_r_2_17_at)
        vpmovsqw %zmm17, %xmm2                      /* 62 e2 7e 48 24 ca */
        POST

FN(l_vpmovsqw_z_r_18_1)
        PRE
AT(l_vpmovsqw_z_r_18_1_at)
        vpmovsqw %zmm1, %xmm18                      /* 62 b2 7e 48 24 ca */
        POST

FN(l_vpmovsqw_z_s_1)
        PRE
AT(l_vpmovsqw_z_s_1_at)
        vpmovsqw %zmm1, (%rbx)                      /* 62 f2 7e 48 24 0b */
        POST

FN(l_vpmovsqw_z_s_17)
        PRE
AT(l_vpmovsqw_z_s_17_at)
        vpmovsqw %zmm17, (%rbx)                     /* 62 e2 7e 48 24 0b */
        POST

FN(l_vpmovsqd_x_r_2_1)
        PRE
AT(l_vpmovsqd_x_r_2_1_at)
        vpmovsqd %xmm1, %xmm2                       /* 62 f2 7e 08 25 ca */
        POST

FN(l_vpmovsqd_x_r_18_17)
        PRE
AT(l_vpmovsqd_x_r_18_17_at)
        vpmovsqd %xmm17, %xmm18                     /* 62 a2 7e 08 25 ca */
        POST

FN(l_vpmovsqd_x_r_2_17)
        PRE
AT(l_vpmovsqd_x_r_2_17_at)
        vpmovsqd %xmm17, %xmm2                      /* 62 e2 7e 08 25 ca */
        POST

FN(l_vpmovsqd_x_r_18_1)
        PRE
AT(l_vpmovsqd_x_r_18_1_at)
        vpmovsqd %xmm1, %xmm18                      /* 62 b2 7e 08 25 ca */
        POST

FN(l_vpmovsqd_x_s_1)
        PRE
AT(l_vpmovsqd_x_s_1_at)
        vpmovsqd %xmm1, (%rbx)                      /* 62 f2 7e 08 25 0b */
        POST

FN(l_vpmovsqd_x_s_17)
        PRE
AT(l_vpmovsqd_x_s_17_at)
        vpmovsqd %xmm17, (%rbx)                     /* 62 e2 7e 08 25 0b */
        POST

FN(l_vpmovsqd_y_r_2_1)
        PRE
AT(l_vpmovsqd_y_r_2_1_at)
        vpmovsqd %ymm1, %xmm2                       /* 62 f2 7e 28 25 ca */
        POST

FN(l_vpmovsqd_y_r_18_17)
        PRE
AT(l_vpmovsqd_y_r_18_17_at)
        vpmovsqd %ymm17, %xmm18                     /* 62 a2 7e 28 25 ca */
        POST

FN(l_vpmovsqd_y_r_2_17)
        PRE
AT(l_vpmovsqd_y_r_2_17_at)
        vpmovsqd %ymm17, %xmm2                      /* 62 e2 7e 28 25 ca */
        POST

FN(l_vpmovsqd_y_r_18_1)
        PRE
AT(l_vpmovsqd_y_r_18_1_at)
        vpmovsqd %ymm1, %xmm18                      /* 62 b2 7e 28 25 ca */
        POST

FN(l_vpmovsqd_y_s_1)
        PRE
AT(l_vpmovsqd_y_s_1_at)
        vpmovsqd %ymm1, (%rbx)                      /* 62 f2 7e 28 25 0b */
        POST

FN(l_vpmovsqd_y_s_17)
        PRE
AT(l_vpmovsqd_y_s_17_at)
        vpmovsqd %ymm17, (%rbx)                     /* 62 e2 7e 28 25 0b */
        POST

FN(l_vpmovsqd_z_r_2_1)
        PRE
AT(l_vpmovsqd_z_r_2_1_at)
        vpmovsqd %zmm1, %ymm2                       /* 62 f2 7e 48 25 ca */
        POST

FN(l_vpmovsqd_z_r_18_17)
        PRE
AT(l_vpmovsqd_z_r_18_17_at)
        vpmovsqd %zmm17, %ymm18                     /* 62 a2 7e 48 25 ca */
        POST

FN(l_vpmovsqd_z_r_2_17)
        PRE
AT(l_vpmovsqd_z_r_2_17_at)
        vpmovsqd %zmm17, %ymm2                      /* 62 e2 7e 48 25 ca */
        POST

FN(l_vpmovsqd_z_r_18_1)
        PRE
AT(l_vpmovsqd_z_r_18_1_at)
        vpmovsqd %zmm1, %ymm18                      /* 62 b2 7e 48 25 ca */
        POST

FN(l_vpmovsqd_z_s_1)
        PRE
AT(l_vpmovsqd_z_s_1_at)
        vpmovsqd %zmm1, (%rbx)                      /* 62 f2 7e 48 25 0b */
        POST

FN(l_vpmovsqd_z_s_17)
        PRE
AT(l_vpmovsqd_z_s_17_at)
        vpmovsqd %zmm17, (%rbx)                     /* 62 e2 7e 48 25 0b */
        POST

FN(l_vpmovuswb_x_r_2_1)
        PRE
AT(l_vpmovuswb_x_r_2_1_at)
        vpmovuswb %xmm1, %xmm2                      /* 62 f2 7e 08 10 ca */
        POST

FN(l_vpmovuswb_x_r_18_17)
        PRE
AT(l_vpmovuswb_x_r_18_17_at)
        vpmovuswb %xmm17, %xmm18                    /* 62 a2 7e 08 10 ca */
        POST

FN(l_vpmovuswb_x_r_2_17)
        PRE
AT(l_vpmovuswb_x_r_2_17_at)
        vpmovuswb %xmm17, %xmm2                     /* 62 e2 7e 08 10 ca */
        POST

FN(l_vpmovuswb_x_r_18_1)
        PRE
AT(l_vpmovuswb_x_r_18_1_at)
        vpmovuswb %xmm1, %xmm18                     /* 62 b2 7e 08 10 ca */
        POST

FN(l_vpmovuswb_x_s_1)
        PRE
AT(l_vpmovuswb_x_s_1_at)
        vpmovuswb %xmm1, (%rbx)                     /* 62 f2 7e 08 10 0b */
        POST

FN(l_vpmovuswb_x_s_17)
        PRE
AT(l_vpmovuswb_x_s_17_at)
        vpmovuswb %xmm17, (%rbx)                    /* 62 e2 7e 08 10 0b */
        POST

FN(l_vpmovuswb_y_r_2_1)
        PRE
AT(l_vpmovuswb_y_r_2_1_at)
        vpmovuswb %ymm1, %xmm2                      /* 62 f2 7e 28 10 ca */
        POST

FN(l_vpmovuswb_y_r_18_17)
        PRE
AT(l_vpmovuswb_y_r_18_17_at)
        vpmovuswb %ymm17, %xmm18                    /* 62 a2 7e 28 10 ca */
        POST

FN(l_vpmovuswb_y_r_2_17)
        PRE
AT(l_vpmovuswb_y_r_2_17_at)
        vpmovuswb %ymm17, %xmm2                     /* 62 e2 7e 28 10 ca */
        POST

FN(l_vpmovuswb_y_r_18_1)
        PRE
AT(l_vpmovuswb_y_r_18_1_at)
        vpmovuswb %ymm1, %xmm18                     /* 62 b2 7e 28 10 ca */
        POST

FN(l_vpmovuswb_y_s_1)
        PRE
AT(l_vpmovuswb_y_s_1_at)
        vpmovuswb %ymm1, (%rbx)                     /* 62 f2 7e 28 10 0b */
        POST

FN(l_vpmovuswb_y_s_17)
        PRE
AT(l_vpmovuswb_y_s_17_at)
        vpmovuswb %ymm17, (%rbx)                    /* 62 e2 7e 28 10 0b */
        POST

FN(l_vpmovuswb_z_r_2_1)
        PRE
AT(l_vpmovuswb_z_r_2_1_at)
        vpmovuswb %zmm1, %ymm2                      /* 62 f2 7e 48 10 ca */
        POST

FN(l_vpmovuswb_z_r_18_17)
        PRE
AT(l_vpmovuswb_z_r_18_17_at)
        vpmovuswb %zmm17, %ymm18                    /* 62 a2 7e 48 10 ca */
        POST

FN(l_vpmovuswb_z_r_2_17)
        PRE
AT(l_vpmovuswb_z_r_2_17_at)
        vpmovuswb %zmm17, %ymm2                     /* 62 e2 7e 48 10 ca */
        POST

FN(l_vpmovuswb_z_r_18_1)
        PRE
AT(l_vpmovuswb_z_r_18_1_at)
        vpmovuswb %zmm1, %ymm18                     /* 62 b2 7e 48 10 ca */
        POST

FN(l_vpmovuswb_z_s_1)
        PRE
AT(l_vpmovuswb_z_s_1_at)
        vpmovuswb %zmm1, (%rbx)                     /* 62 f2 7e 48 10 0b */
        POST

FN(l_vpmovuswb_z_s_17)
        PRE
AT(l_vpmovuswb_z_s_17_at)
        vpmovuswb %zmm17, (%rbx)                    /* 62 e2 7e 48 10 0b */
        POST

FN(l_vpmovusdb_x_r_2_1)
        PRE
AT(l_vpmovusdb_x_r_2_1_at)
        vpmovusdb %xmm1, %xmm2                      /* 62 f2 7e 08 11 ca */
        POST

FN(l_vpmovusdb_x_r_18_17)
        PRE
AT(l_vpmovusdb_x_r_18_17_at)
        vpmovusdb %xmm17, %xmm18                    /* 62 a2 7e 08 11 ca */
        POST

FN(l_vpmovusdb_x_r_2_17)
        PRE
AT(l_vpmovusdb_x_r_2_17_at)
        vpmovusdb %xmm17, %xmm2                     /* 62 e2 7e 08 11 ca */
        POST

FN(l_vpmovusdb_x_r_18_1)
        PRE
AT(l_vpmovusdb_x_r_18_1_at)
        vpmovusdb %xmm1, %xmm18                     /* 62 b2 7e 08 11 ca */
        POST

FN(l_vpmovusdb_x_s_1)
        PRE
AT(l_vpmovusdb_x_s_1_at)
        vpmovusdb %xmm1, (%rbx)                     /* 62 f2 7e 08 11 0b */
        POST

FN(l_vpmovusdb_x_s_17)
        PRE
AT(l_vpmovusdb_x_s_17_at)
        vpmovusdb %xmm17, (%rbx)                    /* 62 e2 7e 08 11 0b */
        POST

FN(l_vpmovusdb_y_r_2_1)
        PRE
AT(l_vpmovusdb_y_r_2_1_at)
        vpmovusdb %ymm1, %xmm2                      /* 62 f2 7e 28 11 ca */
        POST

FN(l_vpmovusdb_y_r_18_17)
        PRE
AT(l_vpmovusdb_y_r_18_17_at)
        vpmovusdb %ymm17, %xmm18                    /* 62 a2 7e 28 11 ca */
        POST

FN(l_vpmovusdb_y_r_2_17)
        PRE
AT(l_vpmovusdb_y_r_2_17_at)
        vpmovusdb %ymm17, %xmm2                     /* 62 e2 7e 28 11 ca */
        POST

FN(l_vpmovusdb_y_r_18_1)
        PRE
AT(l_vpmovusdb_y_r_18_1_at)
        vpmovusdb %ymm1, %xmm18                     /* 62 b2 7e 28 11 ca */
        POST

FN(l_vpmovusdb_y_s_1)
        PRE
AT(l_vpmovusdb_y_s_1_at)
        vpmovusdb %ymm1, (%rbx)                     /* 62 f2 7e 28 11 0b */
        POST

FN(l_vpmovusdb_y_s_17)
        PRE
AT(l_vpmovusdb_y_s_17_at)
        vpmovusdb %ymm17, (%rbx)                    /* 62 e2 7e 28 11 0b */
        POST

FN(l_vpmovusdb_z_r_2_1)
        PRE
AT(l_vpmovusdb_z_r_2_1_at)
        vpmovusdb %zmm1, %xmm2                      /* 62 f2 7e 48 11 ca */
        POST

FN(l_vpmovusdb_z_r_18_17)
        PRE
AT(l_vpmovusdb_z_r_18_17_at)
        vpmovusdb %zmm17, %xmm18                    /* 62 a2 7e 48 11 ca */
        POST

FN(l_vpmovusdb_z_r_2_17)
        PRE
AT(l_vpmovusdb_z_r_2_17_at)
        vpmovusdb %zmm17, %xmm2                     /* 62 e2 7e 48 11 ca */
        POST

FN(l_vpmovusdb_z_r_18_1)
        PRE
AT(l_vpmovusdb_z_r_18_1_at)
        vpmovusdb %zmm1, %xmm18                     /* 62 b2 7e 48 11 ca */
        POST

FN(l_vpmovusdb_z_s_1)
        PRE
AT(l_vpmovusdb_z_s_1_at)
        vpmovusdb %zmm1, (%rbx)                     /* 62 f2 7e 48 11 0b */
        POST

FN(l_vpmovusdb_z_s_17)
        PRE
AT(l_vpmovusdb_z_s_17_at)
        vpmovusdb %zmm17, (%rbx)                    /* 62 e2 7e 48 11 0b */
        POST

FN(l_vpmovusqb_x_r_2_1)
        PRE
AT(l_vpmovusqb_x_r_2_1_at)
        vpmovusqb %xmm1, %xmm2                      /* 62 f2 7e 08 12 ca */
        POST

FN(l_vpmovusqb_x_r_18_17)
        PRE
AT(l_vpmovusqb_x_r_18_17_at)
        vpmovusqb %xmm17, %xmm18                    /* 62 a2 7e 08 12 ca */
        POST

FN(l_vpmovusqb_x_r_2_17)
        PRE
AT(l_vpmovusqb_x_r_2_17_at)
        vpmovusqb %xmm17, %xmm2                     /* 62 e2 7e 08 12 ca */
        POST

FN(l_vpmovusqb_x_r_18_1)
        PRE
AT(l_vpmovusqb_x_r_18_1_at)
        vpmovusqb %xmm1, %xmm18                     /* 62 b2 7e 08 12 ca */
        POST

FN(l_vpmovusqb_x_s_1)
        PRE
AT(l_vpmovusqb_x_s_1_at)
        vpmovusqb %xmm1, (%rbx)                     /* 62 f2 7e 08 12 0b */
        POST

FN(l_vpmovusqb_x_s_17)
        PRE
AT(l_vpmovusqb_x_s_17_at)
        vpmovusqb %xmm17, (%rbx)                    /* 62 e2 7e 08 12 0b */
        POST

FN(l_vpmovusqb_y_r_2_1)
        PRE
AT(l_vpmovusqb_y_r_2_1_at)
        vpmovusqb %ymm1, %xmm2                      /* 62 f2 7e 28 12 ca */
        POST

FN(l_vpmovusqb_y_r_18_17)
        PRE
AT(l_vpmovusqb_y_r_18_17_at)
        vpmovusqb %ymm17, %xmm18                    /* 62 a2 7e 28 12 ca */
        POST

FN(l_vpmovusqb_y_r_2_17)
        PRE
AT(l_vpmovusqb_y_r_2_17_at)
        vpmovusqb %ymm17, %xmm2                     /* 62 e2 7e 28 12 ca */
        POST

FN(l_vpmovusqb_y_r_18_1)
        PRE
AT(l_vpmovusqb_y_r_18_1_at)
        vpmovusqb %ymm1, %xmm18                     /* 62 b2 7e 28 12 ca */
        POST

FN(l_vpmovusqb_y_s_1)
        PRE
AT(l_vpmovusqb_y_s_1_at)
        vpmovusqb %ymm1, (%rbx)                     /* 62 f2 7e 28 12 0b */
        POST

FN(l_vpmovusqb_y_s_17)
        PRE
AT(l_vpmovusqb_y_s_17_at)
        vpmovusqb %ymm17, (%rbx)                    /* 62 e2 7e 28 12 0b */
        POST

FN(l_vpmovusqb_z_r_2_1)
        PRE
AT(l_vpmovusqb_z_r_2_1_at)
        vpmovusqb %zmm1, %xmm2                      /* 62 f2 7e 48 12 ca */
        POST

FN(l_vpmovusqb_z_r_18_17)
        PRE
AT(l_vpmovusqb_z_r_18_17_at)
        vpmovusqb %zmm17, %xmm18                    /* 62 a2 7e 48 12 ca */
        POST

FN(l_vpmovusqb_z_r_2_17)
        PRE
AT(l_vpmovusqb_z_r_2_17_at)
        vpmovusqb %zmm17, %xmm2                     /* 62 e2 7e 48 12 ca */
        POST

FN(l_vpmovusqb_z_r_18_1)
        PRE
AT(l_vpmovusqb_z_r_18_1_at)
        vpmovusqb %zmm1, %xmm18                     /* 62 b2 7e 48 12 ca */
        POST

FN(l_vpmovusqb_z_s_1)
        PRE
AT(l_vpmovusqb_z_s_1_at)
        vpmovusqb %zmm1, (%rbx)                     /* 62 f2 7e 48 12 0b */
        POST

FN(l_vpmovusqb_z_s_17)
        PRE
AT(l_vpmovusqb_z_s_17_at)
        vpmovusqb %zmm17, (%rbx)                    /* 62 e2 7e 48 12 0b */
        POST

FN(l_vpmovusdw_x_r_2_1)
        PRE
AT(l_vpmovusdw_x_r_2_1_at)
        vpmovusdw %xmm1, %xmm2                      /* 62 f2 7e 08 13 ca */
        POST

FN(l_vpmovusdw_x_r_18_17)
        PRE
AT(l_vpmovusdw_x_r_18_17_at)
        vpmovusdw %xmm17, %xmm18                    /* 62 a2 7e 08 13 ca */
        POST

FN(l_vpmovusdw_x_r_2_17)
        PRE
AT(l_vpmovusdw_x_r_2_17_at)
        vpmovusdw %xmm17, %xmm2                     /* 62 e2 7e 08 13 ca */
        POST

FN(l_vpmovusdw_x_r_18_1)
        PRE
AT(l_vpmovusdw_x_r_18_1_at)
        vpmovusdw %xmm1, %xmm18                     /* 62 b2 7e 08 13 ca */
        POST

FN(l_vpmovusdw_x_s_1)
        PRE
AT(l_vpmovusdw_x_s_1_at)
        vpmovusdw %xmm1, (%rbx)                     /* 62 f2 7e 08 13 0b */
        POST

FN(l_vpmovusdw_x_s_17)
        PRE
AT(l_vpmovusdw_x_s_17_at)
        vpmovusdw %xmm17, (%rbx)                    /* 62 e2 7e 08 13 0b */
        POST

FN(l_vpmovusdw_y_r_2_1)
        PRE
AT(l_vpmovusdw_y_r_2_1_at)
        vpmovusdw %ymm1, %xmm2                      /* 62 f2 7e 28 13 ca */
        POST

FN(l_vpmovusdw_y_r_18_17)
        PRE
AT(l_vpmovusdw_y_r_18_17_at)
        vpmovusdw %ymm17, %xmm18                    /* 62 a2 7e 28 13 ca */
        POST

FN(l_vpmovusdw_y_r_2_17)
        PRE
AT(l_vpmovusdw_y_r_2_17_at)
        vpmovusdw %ymm17, %xmm2                     /* 62 e2 7e 28 13 ca */
        POST

FN(l_vpmovusdw_y_r_18_1)
        PRE
AT(l_vpmovusdw_y_r_18_1_at)
        vpmovusdw %ymm1, %xmm18                     /* 62 b2 7e 28 13 ca */
        POST

FN(l_vpmovusdw_y_s_1)
        PRE
AT(l_vpmovusdw_y_s_1_at)
        vpmovusdw %ymm1, (%rbx)                     /* 62 f2 7e 28 13 0b */
        POST

FN(l_vpmovusdw_y_s_17)
        PRE
AT(l_vpmovusdw_y_s_17_at)
        vpmovusdw %ymm17, (%rbx)                    /* 62 e2 7e 28 13 0b */
        POST

FN(l_vpmovusdw_z_r_2_1)
        PRE
AT(l_vpmovusdw_z_r_2_1_at)
        vpmovusdw %zmm1, %ymm2                      /* 62 f2 7e 48 13 ca */
        POST

FN(l_vpmovusdw_z_r_18_17)
        PRE
AT(l_vpmovusdw_z_r_18_17_at)
        vpmovusdw %zmm17, %ymm18                    /* 62 a2 7e 48 13 ca */
        POST

FN(l_vpmovusdw_z_r_2_17)
        PRE
AT(l_vpmovusdw_z_r_2_17_at)
        vpmovusdw %zmm17, %ymm2                     /* 62 e2 7e 48 13 ca */
        POST

FN(l_vpmovusdw_z_r_18_1)
        PRE
AT(l_vpmovusdw_z_r_18_1_at)
        vpmovusdw %zmm1, %ymm18                     /* 62 b2 7e 48 13 ca */
        POST

FN(l_vpmovusdw_z_s_1)
        PRE
AT(l_vpmovusdw_z_s_1_at)
        vpmovusdw %zmm1, (%rbx)                     /* 62 f2 7e 48 13 0b */
        POST

FN(l_vpmovusdw_z_s_17)
        PRE
AT(l_vpmovusdw_z_s_17_at)
        vpmovusdw %zmm17, (%rbx)                    /* 62 e2 7e 48 13 0b */
        POST

FN(l_vpmovusqw_x_r_2_1)
        PRE
AT(l_vpmovusqw_x_r_2_1_at)
        vpmovusqw %xmm1, %xmm2                      /* 62 f2 7e 08 14 ca */
        POST

FN(l_vpmovusqw_x_r_18_17)
        PRE
AT(l_vpmovusqw_x_r_18_17_at)
        vpmovusqw %xmm17, %xmm18                    /* 62 a2 7e 08 14 ca */
        POST

FN(l_vpmovusqw_x_r_2_17)
        PRE
AT(l_vpmovusqw_x_r_2_17_at)
        vpmovusqw %xmm17, %xmm2                     /* 62 e2 7e 08 14 ca */
        POST

FN(l_vpmovusqw_x_r_18_1)
        PRE
AT(l_vpmovusqw_x_r_18_1_at)
        vpmovusqw %xmm1, %xmm18                     /* 62 b2 7e 08 14 ca */
        POST

FN(l_vpmovusqw_x_s_1)
        PRE
AT(l_vpmovusqw_x_s_1_at)
        vpmovusqw %xmm1, (%rbx)                     /* 62 f2 7e 08 14 0b */
        POST

FN(l_vpmovusqw_x_s_17)
        PRE
AT(l_vpmovusqw_x_s_17_at)
        vpmovusqw %xmm17, (%rbx)                    /* 62 e2 7e 08 14 0b */
        POST

FN(l_vpmovusqw_y_r_2_1)
        PRE
AT(l_vpmovusqw_y_r_2_1_at)
        vpmovusqw %ymm1, %xmm2                      /* 62 f2 7e 28 14 ca */
        POST

FN(l_vpmovusqw_y_r_18_17)
        PRE
AT(l_vpmovusqw_y_r_18_17_at)
        vpmovusqw %ymm17, %xmm18                    /* 62 a2 7e 28 14 ca */
        POST

FN(l_vpmovusqw_y_r_2_17)
        PRE
AT(l_vpmovusqw_y_r_2_17_at)
        vpmovusqw %ymm17, %xmm2                     /* 62 e2 7e 28 14 ca */
        POST

FN(l_vpmovusqw_y_r_18_1)
        PRE
AT(l_vpmovusqw_y_r_18_1_at)
        vpmovusqw %ymm1, %xmm18                     /* 62 b2 7e 28 14 ca */
        POST

FN(l_vpmovusqw_y_s_1)
        PRE
AT(l_vpmovusqw_y_s_1_at)
        vpmovusqw %ymm1, (%rbx)                     /* 62 f2 7e 28 14 0b */
        POST

FN(l_vpmovusqw_y_s_17)
        PRE
AT(l_vpmovusqw_y_s_17_at)
        vpmovusqw %ymm17, (%rbx)                    /* 62 e2 7e 28 14 0b */
        POST

FN(l_vpmovusqw_z_r_2_1)
        PRE
AT(l_vpmovusqw_z_r_2_1_at)
        vpmovusqw %zmm1, %xmm2                      /* 62 f2 7e 48 14 ca */
        POST

FN(l_vpmovusqw_z_r_18_17)
        PRE
AT(l_vpmovusqw_z_r_18_17_at)
        vpmovusqw %zmm17, %xmm18                    /* 62 a2 7e 48 14 ca */
        POST

FN(l_vpmovusqw_z_r_2_17)
        PRE
AT(l_vpmovusqw_z_r_2_17_at)
        vpmovusqw %zmm17, %xmm2                     /* 62 e2 7e 48 14 ca */
        POST

FN(l_vpmovusqw_z_r_18_1)
        PRE
AT(l_vpmovusqw_z_r_18_1_at)
        vpmovusqw %zmm1, %xmm18                     /* 62 b2 7e 48 14 ca */
        POST

FN(l_vpmovusqw_z_s_1)
        PRE
AT(l_vpmovusqw_z_s_1_at)
        vpmovusqw %zmm1, (%rbx)                     /* 62 f2 7e 48 14 0b */
        POST

FN(l_vpmovusqw_z_s_17)
        PRE
AT(l_vpmovusqw_z_s_17_at)
        vpmovusqw %zmm17, (%rbx)                    /* 62 e2 7e 48 14 0b */
        POST

FN(l_vpmovusqd_x_r_2_1)
        PRE
AT(l_vpmovusqd_x_r_2_1_at)
        vpmovusqd %xmm1, %xmm2                      /* 62 f2 7e 08 15 ca */
        POST

FN(l_vpmovusqd_x_r_18_17)
        PRE
AT(l_vpmovusqd_x_r_18_17_at)
        vpmovusqd %xmm17, %xmm18                    /* 62 a2 7e 08 15 ca */
        POST

FN(l_vpmovusqd_x_r_2_17)
        PRE
AT(l_vpmovusqd_x_r_2_17_at)
        vpmovusqd %xmm17, %xmm2                     /* 62 e2 7e 08 15 ca */
        POST

FN(l_vpmovusqd_x_r_18_1)
        PRE
AT(l_vpmovusqd_x_r_18_1_at)
        vpmovusqd %xmm1, %xmm18                     /* 62 b2 7e 08 15 ca */
        POST

FN(l_vpmovusqd_x_s_1)
        PRE
AT(l_vpmovusqd_x_s_1_at)
        vpmovusqd %xmm1, (%rbx)                     /* 62 f2 7e 08 15 0b */
        POST

FN(l_vpmovusqd_x_s_17)
        PRE
AT(l_vpmovusqd_x_s_17_at)
        vpmovusqd %xmm17, (%rbx)                    /* 62 e2 7e 08 15 0b */
        POST

FN(l_vpmovusqd_y_r_2_1)
        PRE
AT(l_vpmovusqd_y_r_2_1_at)
        vpmovusqd %ymm1, %xmm2                      /* 62 f2 7e 28 15 ca */
        POST

FN(l_vpmovusqd_y_r_18_17)
        PRE
AT(l_vpmovusqd_y_r_18_17_at)
        vpmovusqd %ymm17, %xmm18                    /* 62 a2 7e 28 15 ca */
        POST

FN(l_vpmovusqd_y_r_2_17)
        PRE
AT(l_vpmovusqd_y_r_2_17_at)
        vpmovusqd %ymm17, %xmm2                     /* 62 e2 7e 28 15 ca */
        POST

FN(l_vpmovusqd_y_r_18_1)
        PRE
AT(l_vpmovusqd_y_r_18_1_at)
        vpmovusqd %ymm1, %xmm18                     /* 62 b2 7e 28 15 ca */
        POST

FN(l_vpmovusqd_y_s_1)
        PRE
AT(l_vpmovusqd_y_s_1_at)
        vpmovusqd %ymm1, (%rbx)                     /* 62 f2 7e 28 15 0b */
        POST

FN(l_vpmovusqd_y_s_17)
        PRE
AT(l_vpmovusqd_y_s_17_at)
        vpmovusqd %ymm17, (%rbx)                    /* 62 e2 7e 28 15 0b */
        POST

FN(l_vpmovusqd_z_r_2_1)
        PRE
AT(l_vpmovusqd_z_r_2_1_at)
        vpmovusqd %zmm1, %ymm2                      /* 62 f2 7e 48 15 ca */
        POST

FN(l_vpmovusqd_z_r_18_17)
        PRE
AT(l_vpmovusqd_z_r_18_17_at)
        vpmovusqd %zmm17, %ymm18                    /* 62 a2 7e 48 15 ca */
        POST

FN(l_vpmovusqd_z_r_2_17)
        PRE
AT(l_vpmovusqd_z_r_2_17_at)
        vpmovusqd %zmm17, %ymm2                     /* 62 e2 7e 48 15 ca */
        POST

FN(l_vpmovusqd_z_r_18_1)
        PRE
AT(l_vpmovusqd_z_r_18_1_at)
        vpmovusqd %zmm1, %ymm18                     /* 62 b2 7e 48 15 ca */
        POST

FN(l_vpmovusqd_z_s_1)
        PRE
AT(l_vpmovusqd_z_s_1_at)
        vpmovusqd %zmm1, (%rbx)                     /* 62 f2 7e 48 15 0b */
        POST

FN(l_vpmovusqd_z_s_17)
        PRE
AT(l_vpmovusqd_z_s_17_at)
        vpmovusqd %zmm17, (%rbx)                    /* 62 e2 7e 48 15 0b */
        POST

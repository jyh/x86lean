/* hwprobe/bound_ops.S — D449 step (c), set AP: the vendor-approximate forms (RCPPS, RCPSS, RSQRTPS legacy; VRCPPS and
   VRSQRTPS at VEX.128 and VEX.256), register forms as the corpus spells them (DEST %xmm0/%ymm0, SRC %xmm1/%ymm1).
   The census reads the line after each AT(...) label as a probed shape of these rows.

   C signature: void b_X(struct bio *p), with
       struct bio { uint32_t src[8], dst[8], out[8]; uint32_t mx_in, mx_out; }   offsets 0 32 64 96 100
   YMM1 := src (256 bits), YMM0 := dst (256 bits, the destination's pre-state), MXCSR := mx_in; the instruction at b_X_at;
   then out := YMM0 (all 256 bits) and mx_out := MXCSR, read immediately after; then the caller's MXCSR is restored and
   VZEROUPPER runs. A legacy form must keep YMM0's bits 255:128 (and RCPSS lanes 1-3), a VEX.128 form zero bits 255:128. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif
#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

#define ENTER                     \
        subq $8, %rsp;            \
        stmxcsr (%rsp);           \
        vmovdqu 0(%rdi), %ymm1;   \
        vmovdqu 32(%rdi), %ymm0;  \
        ldmxcsr 96(%rdi)

#define LEAVE                     \
        stmxcsr 100(%rdi);        \
        vmovdqu %ymm0, 64(%rdi);  \
        ldmxcsr (%rsp);           \
        addq $8, %rsp;            \
        vzeroupper;               \
        ret

        .text

FN(b_rcpps)
        ENTER
AT(b_rcpps_at)
        rcpps %xmm1, %xmm0
        LEAVE

FN(b_rcpss)
        ENTER
AT(b_rcpss_at)
        rcpss %xmm1, %xmm0
        LEAVE

FN(b_rsqrtps)
        ENTER
AT(b_rsqrtps_at)
        rsqrtps %xmm1, %xmm0
        LEAVE

FN(b_vrcpps_x)
        ENTER
AT(b_vrcpps_x_at)
        vrcpps %xmm1, %xmm0
        LEAVE

FN(b_vrcpps_y)
        ENTER
AT(b_vrcpps_y_at)
        vrcpps %ymm1, %ymm0
        LEAVE

FN(b_vrsqrtps_x)
        ENTER
AT(b_vrsqrtps_x_at)
        vrsqrtps %xmm1, %xmm0
        LEAVE

FN(b_vrsqrtps_y)
        ENTER
AT(b_vrsqrtps_y_at)
        vrsqrtps %ymm1, %ymm0
        LEAVE

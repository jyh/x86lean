/* hwprobe/movmsk_ops.S — D433 step (c), set AE: MOVMSKPS / MOVMSKPD (NP 0F 50 /r, 66 0F 50 /r) at `%xmm1, %eax`, and
   VMOVMSKPS / VMOVMSKPD (VEX.128/256.0F/66.0F 50 /r) at `%xmm1, %eax` and `%ymm1, %eax`, one function each, so the bytes the
   processor executes are the assembler's encoding of the line written here and `movmsk_probe.c` refuses the run unless they
   are the bytes `mk_movmsk_rows.py` declares. The census reads the line after each AT(...) label as a probed shape.

   C signature: void x_X(struct kio *p), with
       struct kio { uint8_t y0[32], y1[32]; uint64_t rax_pre, rcx_pre, rax_post, rcx_post; }   offsets 0 32 64 72 80 88
   YMM1 is the SOURCE (ModRM.rm) and RAX the DESTINATION (ModRM.reg). YMM0 and RCX carry distinct values, because they are
   what x86isa's reversed reading would use (source from ModRM.reg = 0, destination ModRM.rm = 1): a row then tells the two
   readings apart. RAX, RCX and R11 are caller-saved; nothing callee-saved is touched. */

#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                       \
        movq %rdi, %r11;          \
        vmovdqu 0(%r11), %ymm0;   \
        vmovdqu 32(%r11), %ymm1;  \
        movq 64(%r11), %rax;      \
        movq 72(%r11), %rcx

#define POST                      \
        movq %rax, 80(%r11);      \
        movq %rcx, 88(%r11);      \
        vzeroupper;               \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

FN(x_movmskps)
        PRE
AT(x_movmskps_at)
        movmskps %xmm1, %eax
        POST

FN(x_movmskpd)
        PRE
AT(x_movmskpd_at)
        movmskpd %xmm1, %eax
        POST

FN(x_vmovmskps128)
        PRE
AT(x_vmovmskps128_at)
        vmovmskps %xmm1, %eax
        POST

FN(x_vmovmskps256)
        PRE
AT(x_vmovmskps256_at)
        vmovmskps %ymm1, %eax
        POST

FN(x_vmovmskpd128)
        PRE
AT(x_vmovmskpd128_at)
        vmovmskpd %xmm1, %eax
        POST

FN(x_vmovmskpd256)
        PRE
AT(x_vmovmskpd256_at)
        vmovmskpd %ymm1, %eax
        POST

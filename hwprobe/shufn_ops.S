/* hwprobe/shufn_ops.S — D415 (set N): one function per (form, imm8) of PINSRB, PINSRW, PEXTRB and PEXTRW (legacy xmm),
   so the bytes the processor executes are the assembler's encoding of the line written here, and `shuf_probe.c`
   (compiled against `shufn_rows.h`) refuses the run unless they are the bytes `mk_shuf_rows.py --set-n` declares.
   PRE, POST, the `struct sio` layout and the register roles are `shuf_ops.S`'s (D336), copied below: XMM0 = a (the
   destination), XMM1 = b (the register source), RBX = &p->b (the memory source, and the stores' destination), RCX = g
   (the GPR source), RAX = the canary (the register extracts' destination). The stores extract from XMM0, never XMM1
   (D362's rule). pextrw's 0F 3A 15 REGISTER form (shape r3) is written by `.byte`, since assemblers choose 0F C5. */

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
        movq 32(%r11), %rcx;    \
        leaq 16(%r11), %rbx;    \
        movabsq $0xc3c3c3c3c3c3c3c3, %rax; \
        pushfq;                 \
        popq %r10;              \
        andq $-0x8d6, %r10;     \
        movq 40(%r11), %rsi;    \
        andq $0x8d5, %rsi;      \
        orq %rsi, %r10;         \
        pushq %r10;             \
        popfq

#define POST                    \
        pushfq;                 \
        popq %r10;              \
        movq %r10, 72(%r11);    \
        movdqu %xmm0, 48(%r11); \
        movq %rax, 64(%r11);    \
        popq %rbx;              \
        ret

#define FN(name) .globl SYM(name); SYM(name):

/* One function: FN, PRE, the `_at` label, the instruction under test, POST. */
#define OP(name, ...) FN(name) PRE; FN(name##_at) __VA_ARGS__; POST

OP(s_pinsrb_rr_i0, pinsrb $0, %ecx, %xmm0)
OP(s_pinsrb_rr_i1, pinsrb $1, %ecx, %xmm0)
OP(s_pinsrb_rr_i5, pinsrb $5, %ecx, %xmm0)
OP(s_pinsrb_rr_i15, pinsrb $15, %ecx, %xmm0)
OP(s_pinsrb_rr_i16, pinsrb $16, %ecx, %xmm0)
OP(s_pinsrb_rr_i21, pinsrb $21, %ecx, %xmm0)
OP(s_pinsrb_rr_i255, pinsrb $255, %ecx, %xmm0)
OP(s_pinsrb_rm_i3, pinsrb $3, (%rbx), %xmm0)
OP(s_pinsrb_rm_i17, pinsrb $17, (%rbx), %xmm0)
OP(s_pinsrw_rr_i0, pinsrw $0, %ecx, %xmm0)
OP(s_pinsrw_rr_i1, pinsrw $1, %ecx, %xmm0)
OP(s_pinsrw_rr_i3, pinsrw $3, %ecx, %xmm0)
OP(s_pinsrw_rr_i7, pinsrw $7, %ecx, %xmm0)
OP(s_pinsrw_rr_i8, pinsrw $8, %ecx, %xmm0)
OP(s_pinsrw_rr_i11, pinsrw $11, %ecx, %xmm0)
OP(s_pinsrw_rr_i255, pinsrw $255, %ecx, %xmm0)
OP(s_pinsrw_rm_i2, pinsrw $2, (%rbx), %xmm0)
OP(s_pinsrw_rm_i9, pinsrw $9, (%rbx), %xmm0)
OP(s_pextrb_rr_i0, pextrb $0, %xmm1, %eax)
OP(s_pextrb_rr_i1, pextrb $1, %xmm1, %eax)
OP(s_pextrb_rr_i5, pextrb $5, %xmm1, %eax)
OP(s_pextrb_rr_i15, pextrb $15, %xmm1, %eax)
OP(s_pextrb_rr_i16, pextrb $16, %xmm1, %eax)
OP(s_pextrb_rr_i31, pextrb $31, %xmm1, %eax)
OP(s_pextrb_rr_i255, pextrb $255, %xmm1, %eax)
OP(s_pextrb_mr_i0, pextrb $0, %xmm0, (%rbx))
OP(s_pextrb_mr_i7, pextrb $7, %xmm0, (%rbx))
OP(s_pextrb_mr_i25, pextrb $25, %xmm0, (%rbx))
OP(s_pextrw_rr_i0, pextrw $0, %xmm1, %eax)
OP(s_pextrw_rr_i1, pextrw $1, %xmm1, %eax)
OP(s_pextrw_rr_i3, pextrw $3, %xmm1, %eax)
OP(s_pextrw_rr_i7, pextrw $7, %xmm1, %eax)
OP(s_pextrw_rr_i8, pextrw $8, %xmm1, %eax)
OP(s_pextrw_rr_i13, pextrw $13, %xmm1, %eax)
OP(s_pextrw_rr_i255, pextrw $255, %xmm1, %eax)
OP(s_pextrw_r3_i0, .byte 0x66, 0x0f, 0x3a, 0x15, 0xc8, 0)
OP(s_pextrw_r3_i3, .byte 0x66, 0x0f, 0x3a, 0x15, 0xc8, 3)
OP(s_pextrw_r3_i7, .byte 0x66, 0x0f, 0x3a, 0x15, 0xc8, 7)
OP(s_pextrw_r3_i8, .byte 0x66, 0x0f, 0x3a, 0x15, 0xc8, 8)
OP(s_pextrw_r3_i255, .byte 0x66, 0x0f, 0x3a, 0x15, 0xc8, 255)
OP(s_pextrw_mr_i0, pextrw $0, %xmm0, (%rbx))
OP(s_pextrw_mr_i5, pextrw $5, %xmm0, (%rbx))
OP(s_pextrw_mr_i12, pextrw $12, %xmm0, (%rbx))

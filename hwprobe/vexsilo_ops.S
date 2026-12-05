/* hwprobe/vexsilo_ops.S — D415: one function per VEX.128 `vpinsr{b,w,d,q}` / `vpextr{b,w,d,q}` form and imm8 under
   test — GPR or m → xmm (an NDS merge into XMM3 from XMM2), xmm → GPR, and xmm → m — so the bytes the processor executes
   are the assembler's encoding of the line written here, and `vexsilo_probe.c` refuses the run unless they are the bytes
   `mk_vexsilo_rows.py` declares. PRE and POST, the `struct xio` layout and the register roles are `vexsilf_ops.S`'s
   (D371), copied: DEST = YMM3 or RAX, SOURCE = YMM1 or RAX, SRC1 = YMM2, the memory operand `(%rbx)` with
   RBX = &mem[off]. vpextrw's 0F 3A 15 REGISTER encoding is written by `.byte`, since assemblers choose 0F C5. */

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

FN(x_vpinsrb_ins_i0)
        PRE
AT(x_vpinsrb_ins_i0_at)
        vpinsrb $0, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrb_ins_i9)
        PRE
AT(x_vpinsrb_ins_i9_at)
        vpinsrb $9, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrb_ins_i15)
        PRE
AT(x_vpinsrb_ins_i15_at)
        vpinsrb $15, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrb_ins_i21)
        PRE
AT(x_vpinsrb_ins_i21_at)
        vpinsrb $21, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrw_ins_i0)
        PRE
AT(x_vpinsrw_ins_i0_at)
        vpinsrw $0, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrw_ins_i3)
        PRE
AT(x_vpinsrw_ins_i3_at)
        vpinsrw $3, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrw_ins_i7)
        PRE
AT(x_vpinsrw_ins_i7_at)
        vpinsrw $7, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrw_ins_i13)
        PRE
AT(x_vpinsrw_ins_i13_at)
        vpinsrw $13, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrd_ins_i0)
        PRE
AT(x_vpinsrd_ins_i0_at)
        vpinsrd $0, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrd_ins_i1)
        PRE
AT(x_vpinsrd_ins_i1_at)
        vpinsrd $1, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrd_ins_i3)
        PRE
AT(x_vpinsrd_ins_i3_at)
        vpinsrd $3, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrd_ins_i6)
        PRE
AT(x_vpinsrd_ins_i6_at)
        vpinsrd $6, %eax, %xmm2, %xmm3
        POST

FN(x_vpinsrq_ins_i0)
        PRE
AT(x_vpinsrq_ins_i0_at)
        vpinsrq $0, %rax, %xmm2, %xmm3
        POST

FN(x_vpinsrq_ins_i1)
        PRE
AT(x_vpinsrq_ins_i1_at)
        vpinsrq $1, %rax, %xmm2, %xmm3
        POST

FN(x_vpinsrq_ins_i2)
        PRE
AT(x_vpinsrq_ins_i2_at)
        vpinsrq $2, %rax, %xmm2, %xmm3
        POST

FN(x_vpinsrq_ins_i255)
        PRE
AT(x_vpinsrq_ins_i255_at)
        vpinsrq $255, %rax, %xmm2, %xmm3
        POST

FN(x_vpinsrb_insm_i0)
        PRE
AT(x_vpinsrb_insm_i0_at)
        vpinsrb $0, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrb_insm_i9)
        PRE
AT(x_vpinsrb_insm_i9_at)
        vpinsrb $9, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrb_insm_i15)
        PRE
AT(x_vpinsrb_insm_i15_at)
        vpinsrb $15, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrb_insm_i21)
        PRE
AT(x_vpinsrb_insm_i21_at)
        vpinsrb $21, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrw_insm_i0)
        PRE
AT(x_vpinsrw_insm_i0_at)
        vpinsrw $0, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrw_insm_i3)
        PRE
AT(x_vpinsrw_insm_i3_at)
        vpinsrw $3, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrw_insm_i7)
        PRE
AT(x_vpinsrw_insm_i7_at)
        vpinsrw $7, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrw_insm_i13)
        PRE
AT(x_vpinsrw_insm_i13_at)
        vpinsrw $13, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrd_insm_i0)
        PRE
AT(x_vpinsrd_insm_i0_at)
        vpinsrd $0, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrd_insm_i1)
        PRE
AT(x_vpinsrd_insm_i1_at)
        vpinsrd $1, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrd_insm_i3)
        PRE
AT(x_vpinsrd_insm_i3_at)
        vpinsrd $3, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrd_insm_i6)
        PRE
AT(x_vpinsrd_insm_i6_at)
        vpinsrd $6, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrq_insm_i0)
        PRE
AT(x_vpinsrq_insm_i0_at)
        vpinsrq $0, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrq_insm_i1)
        PRE
AT(x_vpinsrq_insm_i1_at)
        vpinsrq $1, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrq_insm_i2)
        PRE
AT(x_vpinsrq_insm_i2_at)
        vpinsrq $2, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpinsrq_insm_i255)
        PRE
AT(x_vpinsrq_insm_i255_at)
        vpinsrq $255, (%rbx), %xmm2, %xmm3
        POST

FN(x_vpextrb_ext_i0)
        PRE
AT(x_vpextrb_ext_i0_at)
        vpextrb $0, %xmm1, %eax
        POST

FN(x_vpextrb_ext_i9)
        PRE
AT(x_vpextrb_ext_i9_at)
        vpextrb $9, %xmm1, %eax
        POST

FN(x_vpextrb_ext_i15)
        PRE
AT(x_vpextrb_ext_i15_at)
        vpextrb $15, %xmm1, %eax
        POST

FN(x_vpextrb_ext_i21)
        PRE
AT(x_vpextrb_ext_i21_at)
        vpextrb $21, %xmm1, %eax
        POST

FN(x_vpextrw_ext_i0)
        PRE
AT(x_vpextrw_ext_i0_at)
        vpextrw $0, %xmm1, %eax
        POST

FN(x_vpextrw_ext_i3)
        PRE
AT(x_vpextrw_ext_i3_at)
        vpextrw $3, %xmm1, %eax
        POST

FN(x_vpextrw_ext_i7)
        PRE
AT(x_vpextrw_ext_i7_at)
        vpextrw $7, %xmm1, %eax
        POST

FN(x_vpextrw_ext_i13)
        PRE
AT(x_vpextrw_ext_i13_at)
        vpextrw $13, %xmm1, %eax
        POST

FN(x_vpextrd_ext_i0)
        PRE
AT(x_vpextrd_ext_i0_at)
        vpextrd $0, %xmm1, %eax
        POST

FN(x_vpextrd_ext_i1)
        PRE
AT(x_vpextrd_ext_i1_at)
        vpextrd $1, %xmm1, %eax
        POST

FN(x_vpextrd_ext_i3)
        PRE
AT(x_vpextrd_ext_i3_at)
        vpextrd $3, %xmm1, %eax
        POST

FN(x_vpextrd_ext_i6)
        PRE
AT(x_vpextrd_ext_i6_at)
        vpextrd $6, %xmm1, %eax
        POST

FN(x_vpextrq_ext_i0)
        PRE
AT(x_vpextrq_ext_i0_at)
        vpextrq $0, %xmm1, %rax
        POST

FN(x_vpextrq_ext_i1)
        PRE
AT(x_vpextrq_ext_i1_at)
        vpextrq $1, %xmm1, %rax
        POST

FN(x_vpextrq_ext_i2)
        PRE
AT(x_vpextrq_ext_i2_at)
        vpextrq $2, %xmm1, %rax
        POST

FN(x_vpextrq_ext_i255)
        PRE
AT(x_vpextrq_ext_i255_at)
        vpextrq $255, %xmm1, %rax
        POST

FN(x_vpextrw_ext3_i0)
        PRE
AT(x_vpextrw_ext3_i0_at)
        .byte 0xc4, 0xe3, 0x79, 0x15, 0xc8, 0
        POST

FN(x_vpextrw_ext3_i3)
        PRE
AT(x_vpextrw_ext3_i3_at)
        .byte 0xc4, 0xe3, 0x79, 0x15, 0xc8, 3
        POST

FN(x_vpextrw_ext3_i7)
        PRE
AT(x_vpextrw_ext3_i7_at)
        .byte 0xc4, 0xe3, 0x79, 0x15, 0xc8, 7
        POST

FN(x_vpextrw_ext3_i13)
        PRE
AT(x_vpextrw_ext3_i13_at)
        .byte 0xc4, 0xe3, 0x79, 0x15, 0xc8, 13
        POST

FN(x_vpextrb_extm_i0)
        PRE
AT(x_vpextrb_extm_i0_at)
        vpextrb $0, %xmm1, (%rbx)
        POST

FN(x_vpextrb_extm_i9)
        PRE
AT(x_vpextrb_extm_i9_at)
        vpextrb $9, %xmm1, (%rbx)
        POST

FN(x_vpextrb_extm_i15)
        PRE
AT(x_vpextrb_extm_i15_at)
        vpextrb $15, %xmm1, (%rbx)
        POST

FN(x_vpextrb_extm_i21)
        PRE
AT(x_vpextrb_extm_i21_at)
        vpextrb $21, %xmm1, (%rbx)
        POST

FN(x_vpextrw_extm_i0)
        PRE
AT(x_vpextrw_extm_i0_at)
        vpextrw $0, %xmm1, (%rbx)
        POST

FN(x_vpextrw_extm_i3)
        PRE
AT(x_vpextrw_extm_i3_at)
        vpextrw $3, %xmm1, (%rbx)
        POST

FN(x_vpextrw_extm_i7)
        PRE
AT(x_vpextrw_extm_i7_at)
        vpextrw $7, %xmm1, (%rbx)
        POST

FN(x_vpextrw_extm_i13)
        PRE
AT(x_vpextrw_extm_i13_at)
        vpextrw $13, %xmm1, (%rbx)
        POST

FN(x_vpextrd_extm_i0)
        PRE
AT(x_vpextrd_extm_i0_at)
        vpextrd $0, %xmm1, (%rbx)
        POST

FN(x_vpextrd_extm_i1)
        PRE
AT(x_vpextrd_extm_i1_at)
        vpextrd $1, %xmm1, (%rbx)
        POST

FN(x_vpextrd_extm_i3)
        PRE
AT(x_vpextrd_extm_i3_at)
        vpextrd $3, %xmm1, (%rbx)
        POST

FN(x_vpextrd_extm_i6)
        PRE
AT(x_vpextrd_extm_i6_at)
        vpextrd $6, %xmm1, (%rbx)
        POST

FN(x_vpextrq_extm_i0)
        PRE
AT(x_vpextrq_extm_i0_at)
        vpextrq $0, %xmm1, (%rbx)
        POST

FN(x_vpextrq_extm_i1)
        PRE
AT(x_vpextrq_extm_i1_at)
        vpextrq $1, %xmm1, (%rbx)
        POST

FN(x_vpextrq_extm_i2)
        PRE
AT(x_vpextrq_extm_i2_at)
        vpextrq $2, %xmm1, (%rbx)
        POST

FN(x_vpextrq_extm_i255)
        PRE
AT(x_vpextrq_extm_i255_at)
        vpextrq $255, %xmm1, (%rbx)
        POST

/* hwprobe/mxcsr_prepost.h — D432 set AD: PRE, POST and the label macros shared by `mxcsr_ops.S` and `mxcsr_main.S`.
   struct mio { uint64_t mx_pre, mx_post, off, pad; uint8_t mem[64]; }   offsets 0 8 16 24 32 */
#ifdef __APPLE__
#define SYM(x) _##x
#else
#define SYM(x) x
#endif

        .text

#define PRE                       \
        pushq %rbx;               \
        movq %rdi, %r11;          \
        leaq 32(%r11), %rbx;      \
        addq 16(%r11), %rbx;      \
        subq $8, %rsp;            \
        stmxcsr (%rsp);           \
        ldmxcsr 0(%r11)

#define POST                      \
        stmxcsr 8(%r11);          \
        ldmxcsr (%rsp);           \
        addq $8, %rsp;            \
        popq %rbx;                \
        ret

#define FN(name) .globl SYM(name); SYM(name):
#define AT(name) .globl SYM(name); SYM(name):

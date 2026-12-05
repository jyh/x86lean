/* hwprobe/mxcsr_ops.S — D432 step (c), set AD: the VEX forms VLDMXCSR and VSTMXCSR (VEX.LZ.0F.WIG AE /2, /3) at `(%rbx)` and
   `4(%rbx)`, one function each, so the bytes the processor executes are the assembler's encoding of the line written here
   and `mxcsr_probe.c` refuses the run unless they are the bytes `mk_mxcsr_rows.py` declares. The census reads the line
   after each AT(...) label as a probed shape of these `siliconTable` rows. The legacy forms are in `mxcsr_main.S`.

   C signature: void x_X(struct mio *p), with
       struct mio { uint64_t mx_pre, mx_post, off, pad; uint8_t mem[64]; }   offsets 0 8 16 24 32
   PRE saves the caller's MXCSR on the stack, points RBX (callee-saved, pushed) at &mem[off] and loads MXCSR := mx_pre.
   POST stores MXCSR into mx_post and restores the caller's. A #GP skips POST; the caller catches the signal (sigsetjmp)
   and restores MXCSR itself. */

#include "mxcsr_prepost.h"

FN(x_vldmxcsr_r)
        PRE
AT(x_vldmxcsr_r_at)
        vldmxcsr (%rbx)
        POST

FN(x_vldmxcsr_d)
        PRE
AT(x_vldmxcsr_d_at)
        vldmxcsr 4(%rbx)
        POST

FN(x_vstmxcsr_r)
        PRE
AT(x_vstmxcsr_r_at)
        vstmxcsr (%rbx)
        POST

FN(x_vstmxcsr_d)
        PRE
AT(x_vstmxcsr_d_at)
        vstmxcsr 4(%rbx)
        POST

/* hwprobe/mxcsr_main.S — D432 step (c), set AD: the LEGACY forms LDMXCSR and STMXCSR (NP 0F AE /2, /3) at `(%rbx)` and
   `4(%rbx)`. They are main-table forms refereed by the DIFFERENTIAL, and are here only because the processor is the referee
   for the reserved-bit #GP that x86isa does not raise. ⛔ DELIBERATELY NOT AN `_ops.S` FILE: the census reads every
   `_ops.S` file under hwprobe as forms of SILICON rows (demand_census.forms_inputs), and these are not silicon rows
   (D409 kept its main-table packs inline for the same reason). Same struct, PRE and POST as `mxcsr_ops.S`. */

#include "mxcsr_prepost.h"

FN(x_ldmxcsr_r)
        PRE
AT(x_ldmxcsr_r_at)
        ldmxcsr (%rbx)
        POST

FN(x_ldmxcsr_d)
        PRE
AT(x_ldmxcsr_d_at)
        ldmxcsr 4(%rbx)
        POST

FN(x_stmxcsr_r)
        PRE
AT(x_stmxcsr_r_at)
        stmxcsr (%rbx)
        POST

FN(x_stmxcsr_d)
        PRE
AT(x_stmxcsr_d_at)
        stmxcsr 4(%rbx)
        POST

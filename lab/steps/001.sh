set -e
gcc -O1 -o probe probe.c sse_ops.S
sed 's/"rows.h"/"rows_plant.h"/' probe.c > probe_plant.c
sed 's/"rows.h"/"rows_badop.h"/' probe.c > probe_badop.c
gcc -O1 -o probe_plant probe_plant.c sse_ops.S
gcc -O1 -o probe_badop probe_badop.c sse_ops.S
sed 's/"rows.h"/"rows_pplant.h"/' probe.c > probe_pplant.c
sed 's/"rows.h"/"rows_pbadop.h"/' probe.c > probe_pbadop.c
gcc -O1 -o probe_pplant probe_pplant.c sse_ops.S
gcc -O1 -o probe_pbadop probe_pbadop.c sse_ops.S
gcc -O1 -o int_probe int_probe.c int_ops.S
sed 's/"int_rows.h"/"int_rows_plant.h"/' int_probe.c > int_probe_plant.c
sed 's/"int_rows.h"/"int_rows_badop.h"/' int_probe.c > int_probe_badop.c
gcc -O1 -o int_probe_plant int_probe_plant.c int_ops.S
gcc -O1 -o int_probe_badop int_probe_badop.c int_ops.S
sed 's/"int_rows.h"/"int_rows_plantnew.h"/' int_probe.c > int_probe_plantnew.c
gcc -O1 -o int_probe_plantnew int_probe_plantnew.c int_ops.S
gcc -O1 -o bitstr_probe bitstr_probe.c bitstr_ops.S
for v in plant pmem stray badop; do
  sed "s/\"bitstr_rows.h\"/\"bitstr_rows_$v.h\"/" bitstr_probe.c > bitstr_probe_$v.c
  gcc -O1 -o bitstr_probe_$v bitstr_probe_$v.c bitstr_ops.S
done
gcc -O1 -o shuf_probe shuf_probe.c shuf_ops.S
for v in plant badop zx mem; do
  sed "s/\"shuf_rows.h\"/\"shuf_rows_$v.h\"/" shuf_probe.c > shuf_probe_$v.c
  gcc -O1 -o shuf_probe_$v shuf_probe_$v.c shuf_ops.S
done
# D415: set N, D336's probe source compiled against its own rows and functions.
for v in "" _plant _zxb _badop; do
  sed "s/\"shuf_rows.h\"/\"shufn_rows$v.h\"/" shuf_probe.c > shufn_probe$v.c
  gcc -O1 -o shufn_probe$v shufn_probe$v.c shufn_ops.S
done
gcc -O1 -o simda_probe simda_probe.c simda_ops.S
for v in plant badop; do
  sed "s/\"simda_rows.h\"/\"simda_rows_$v.h\"/" simda_probe.c > simda_probe_$v.c
  gcc -O1 -o simda_probe_$v simda_probe_$v.c simda_ops.S
done
# D373: set B runs the SAME probe source against its own rows header and its own .S.
for v in "" _plant _badop; do
  sed "s/\"simda_rows.h\"/\"simdb_rows$v.h\"/" simda_probe.c > simdb_probe$v.c
  gcc -O1 -o simdb_probe$v simdb_probe$v.c simdb_ops.S
done
# D384: set C (wave E's legacy forms), the same probe source again.
for v in "" _plant _badop; do
  sed "s/\"simda_rows.h\"/\"simdc_rows$v.h\"/" simda_probe.c > simdc_probe$v.c
  gcc -O1 -o simdc_probe$v simdc_probe$v.c simdc_ops.S
done
# D414: set D (D411 §1's part C at xmm), the same probe source again.
for v in "" _plant _badop; do
  sed "s/\"simda_rows.h\"/\"simdd_rows$v.h\"/" simda_probe.c > simdd_probe$v.c
  gcc -O1 -o simdd_probe$v simdd_probe$v.c simdd_ops.S
done
# D419: set E (D409's five kinds at xmm), the same probe source again.
for v in "" _plant _badop; do
  sed "s/\"simda_rows.h\"/\"simde_rows$v.h\"/" simda_probe.c > simde_probe$v.c
  gcc -O1 -o simde_probe$v simde_probe$v.c simde_ops.S
done
# D420: set F (PHADDW, PHADDD at xmm), the same probe source again.
for v in "" _plant _badop; do
  sed "s/\"simda_rows.h\"/\"simdf_rows$v.h\"/" simda_probe.c > simdf_probe$v.c
  gcc -O1 -o simdf_probe$v simdf_probe$v.c simdf_ops.S
done
gcc -O1 -o sha_probe sha_probe.c sha_ops.S
for v in plant badop wk; do
  sed "s/\"sha_rows.h\"/\"sha_rows_$v.h\"/" sha_probe.c > sha_probe_$v.c
  gcc -O1 -o sha_probe_$v sha_probe_$v.c sha_ops.S
done
gcc -O1 -o aes_probe aes_probe.c aes_ops.S
for v in plant badop hi; do
  sed "s/\"aes_rows.h\"/\"aes_rows_$v.h\"/" aes_probe.c > aes_probe_$v.c
  gcc -O1 -o aes_probe_$v aes_probe_$v.c aes_ops.S
done
# D446: set AR, the same probe source with -DCLMUL256 (the leaf-7 feature check and the brand line).
for v in "" _plant _badop _hi; do
  sed "s/\"aes_rows.h\"/\"aesy_rows$v.h\"/" aes_probe.c > aesy_probe$v.c
  gcc -O1 -DCLMUL256 -o aesy_probe$v aesy_probe$v.c aes_ops.S
done
# D449: set AP.
gcc -O1 -o bound_probe bound_probe.c bound_ops.S
sed 's/"bound_rows.h"/"bound_rows_badop.h"/' bound_probe.c > bound_probe_badop.c
gcc -O1 -o bound_probe_badop bound_probe_badop.c bound_ops.S
gcc -O1 -o vexsil_probe vexsil_probe.c vexsil_ops.S
for v in plant badop hi; do
  sed "s/\"vexsil_rows.h\"/\"vexsil_rows_$v.h\"/" vexsil_probe.c > vexsil_probe_$v.c
  gcc -O1 -o vexsil_probe_$v vexsil_probe_$v.c vexsil_ops.S
done
gcc -O1 -o vexsilb_probe vexsilb_probe.c vexsilb_ops.S
for v in plant badop hi; do
  sed "s/\"vexsilb_rows.h\"/\"vexsilb_rows_$v.h\"/" vexsilb_probe.c > vexsilb_probe_$v.c
  gcc -O1 -o vexsilb_probe_$v vexsilb_probe_$v.c vexsilb_ops.S
done
gcc -O1 -o vexsilc_probe vexsilc_probe.c vexsilc_ops.S
for v in plant badop hi; do
  sed "s/\"vexsilc_rows.h\"/\"vexsilc_rows_$v.h\"/" vexsilc_probe.c > vexsilc_probe_$v.c
  gcc -O1 -o vexsilc_probe_$v vexsilc_probe_$v.c vexsilc_ops.S
done
gcc -O1 -o vexsild_probe vexsild_probe.c vexsild_ops.S
for v in plant plant-op plant-nf plant-a0 plant-f; do
  sed "s/\"vexsild_rows.h\"/\"vexsild_rows_$v.h\"/" vexsild_probe.c > vexsild_probe_$v.c
  gcc -O1 -o vexsild_probe_$v vexsild_probe_$v.c vexsild_ops.S
done
gcc -O1 -o vexsile_probe vexsile_probe.c vexsile_ops.S
for v in plant badop hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsile_rows_$v.h\"/" vexsile_probe.c > vexsile_probe_$v.c
  gcc -O1 -o vexsile_probe_$v vexsile_probe_$v.c vexsile_ops.S
done
# D415: D371's probe source, compiled against the VEX.128 vpinsr / vpextr rows.
for v in "" _plant _badop _zx _mem; do
  sed "s/\"vexsilf_rows.h\"/\"vexsilo_rows$v.h\"/" vexsilf_probe.c > vexsilo_probe$v.c
  gcc -O1 -o vexsilo_probe$v vexsilo_probe$v.c vexsilo_ops.S
done
# D376: D371's probe source, compiled against the movntdqa / VEX half-move rows.
for v in "" _plant _badop _hi _mem; do
  sed "s/\"vexsilf_rows.h\"/\"vexsili_rows$v.h\"/" vexsilf_probe.c > vexsili_probe$v.c
  gcc -O1 -o vexsili_probe$v vexsili_probe$v.c vexsili_ops.S
done
# D379: D371's probe source, compiled against the pabs / pmulld rows.
for v in "" _plant _badop _hi _mem; do
  sed "s/\"vexsilf_rows.h\"/\"vexsilj_rows$v.h\"/" vexsilf_probe.c > vexsilj_probe$v.c
  gcc -O1 -o vexsilj_probe$v vexsilj_probe$v.c vexsilj_ops.S
done
# D375: D371's probe source (an EXPECTED buffer), compiled against the lane insert/extract rows.
for v in "" _plant _badop _hi _mem; do
  sed "s/\"vexsilf_rows.h\"/\"vexsilh_rows$v.h\"/" vexsilf_probe.c > vexsilh_probe$v.c
  gcc -O1 -o vexsilh_probe$v vexsilh_probe$v.c vexsilh_ops.S
done
# D374: D361's probe source, compiled against the VEX-twin rows and their own .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilg_rows$v.h\"/" vexsile_probe.c > vexsilg_probe$v.c
  gcc -O1 -o vexsilg_probe$v vexsilg_probe$v.c vexsilg_ops.S
done
# D384: the same probe source, compiled against wave E's VEX-twin rows and their own .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilk_rows$v.h\"/" vexsile_probe.c > vexsilk_probe$v.c
  gcc -O1 -o vexsilk_probe$v vexsilk_probe$v.c vexsilk_ops.S
done
# D414: the same probe source, compiled against set D's VEX-twin rows and their own .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsiln_rows$v.h\"/" vexsile_probe.c > vexsiln_probe$v.c
  gcc -O1 -o vexsiln_probe$v vexsiln_probe$v.c vexsiln_ops.S
done
# D417: the same probe source, compiled against the VEX logical-shift rows (sets p and q) and their generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilp_rows$v.h\"/" vexsile_probe.c > vexsilp_probe$v.c
  gcc -O1 -o vexsilp_probe$v vexsilp_probe$v.c vexsilp_ops.S
done
# D420: the same probe source, compiled against set R's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilr_rows$v.h\"/" vexsile_probe.c > vexsilr_probe$v.c
  gcc -O1 -o vexsilr_probe$v vexsilr_probe$v.c vexsilr_ops.S
done
# D422: the same probe source, compiled against set T's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilt_rows$v.h\"/" vexsile_probe.c > vexsilt_probe$v.c
  gcc -O1 -o vexsilt_probe$v vexsilt_probe$v.c vexsilt_ops.S
done
# D423: the same probe source, compiled against set U's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilu_rows$v.h\"/" vexsile_probe.c > vexsilu_probe$v.c
  gcc -O1 -o vexsilu_probe$v vexsilu_probe$v.c vexsilu_ops.S
done
# D424: the same probe source, compiled against set V's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilv_rows$v.h\"/" vexsile_probe.c > vexsilv_probe$v.c
  gcc -O1 -o vexsilv_probe$v vexsilv_probe$v.c vexsilv_ops.S
done
# D425: the same probe source, compiled against set W's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilw_rows$v.h\"/" vexsile_probe.c > vexsilw_probe$v.c
  gcc -O1 -o vexsilw_probe$v vexsilw_probe$v.c vexsilw_ops.S
done
# D426: the same probe source, compiled against set X's rows and its generated .S (no VEX.128 form, so no _hi).
for v in "" _plant _badop; do
  sed "s/\"vexsile_rows.h\"/\"vexsilx_rows$v.h\"/" vexsile_probe.c > vexsilx_probe$v.c
  gcc -O1 -o vexsilx_probe$v vexsilx_probe$v.c vexsilx_ops.S
done
# D427: the same probe source, compiled against set Y's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsily_rows$v.h\"/" vexsile_probe.c > vexsily_probe$v.c
  gcc -O1 -o vexsily_probe$v vexsily_probe$v.c vexsily_ops.S
done
# D428: the same probe source, compiled against set Z's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilz_rows$v.h\"/" vexsile_probe.c > vexsilz_probe$v.c
  gcc -O1 -o vexsilz_probe$v vexsilz_probe$v.c vexsilz_ops.S
done
# D429: the same probe source, compiled against set AA's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilaa_rows$v.h\"/" vexsile_probe.c > vexsilaa_probe$v.c
  gcc -O1 -o vexsilaa_probe$v vexsilaa_probe$v.c vexsilaa_ops.S
done
# D430: the same probe source, compiled against set AB's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilab_rows$v.h\"/" vexsile_probe.c > vexsilab_probe$v.c
  gcc -O1 -o vexsilab_probe$v vexsilab_probe$v.c vexsilab_ops.S
done
# D431: the same probe source, compiled against set AC's rows and its generated .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsilac_rows$v.h\"/" vexsile_probe.c > vexsilac_probe$v.c
  gcc -O1 -o vexsilac_probe$v vexsilac_probe$v.c vexsilac_ops.S
done
# D421: D371's probe source (an EXPECTED buffer), compiled against set S's rows and its generated .S.
for v in "" _plant _badop _mem; do
  sed "s/\"vexsilf_rows.h\"/\"vexsils_rows$v.h\"/" vexsilf_probe.c > vexsils_probe$v.c
  gcc -O1 -o vexsils_probe$v vexsils_probe$v.c vexsils_ops.S
done
# D393: the same probe source, compiled against wave F's VEX-unpack rows and their own (generated) .S.
for v in "" _plant _badop _hi; do
  sed "s/\"vexsile_rows.h\"/\"vexsill_rows$v.h\"/" vexsile_probe.c > vexsill_probe$v.c
  gcc -O1 -o vexsill_probe$v vexsill_probe$v.c vexsill_ops.S
done
# D394: the VEX scalar floating-point forms; its own probe (vexsile_probe.c plus the buffer's expected bytes,
# because the two store forms write memory).
for v in "" _plant _badop _hi; do
  sed "s/\"vexsilm_rows.h\"/\"vexsilm_rows$v.h\"/" vexsilm_probe.c > vexsilm_probe_run$v.c
  gcc -O1 -o vexsilm_probe$v vexsilm_probe_run$v.c vexsilm_ops.S
done
gcc -O1 -o vexsilf_probe vexsilf_probe.c vexsilf_ops.S
for v in plant badop hi mem; do
  sed "s/\"vexsilf_rows.h\"/\"vexsilf_rows_$v.h\"/" vexsilf_probe.c > vexsilf_probe_$v.c
  gcc -O1 -o vexsilf_probe_$v vexsilf_probe_$v.c vexsilf_ops.S
done


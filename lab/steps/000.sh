set -e
python3 ref_mul.py
python3 mk_rows.py > rows.h
python3 mk_rows.py --plant > rows_plant.h
python3 mk_rows.py --plant-op > rows_badop.h
python3 mk_rows.py --plant-packed > rows_pplant.h
python3 mk_rows.py --plant-pop > rows_pbadop.h
python3 mk_int_rows.py > int_rows.h
python3 mk_int_rows.py --plant > int_rows_plant.h
python3 mk_int_rows.py --plant-op > int_rows_badop.h
python3 mk_int_rows.py --plant-new > int_rows_plantnew.h
python3 mk_bitstr_rows.py > bitstr_rows.h
python3 mk_bitstr_rows.py --plant > bitstr_rows_plant.h
python3 mk_bitstr_rows.py --plant-mem > bitstr_rows_pmem.h
python3 mk_bitstr_rows.py --plant-stray > bitstr_rows_stray.h
python3 mk_bitstr_rows.py --plant-op > bitstr_rows_badop.h
python3 mk_shuf_rows.py > shuf_rows.h
python3 mk_shuf_rows.py --plant > shuf_rows_plant.h
python3 mk_shuf_rows.py --plant-op > shuf_rows_badop.h
python3 mk_shuf_rows.py --plant-zx > shuf_rows_zx.h
python3 mk_shuf_rows.py --plant-mem > shuf_rows_mem.h
python3 mk_shuf_rows.py --set-n > shufn_rows.h
python3 mk_shuf_rows.py --set-n --plant > shufn_rows_plant.h
python3 mk_shuf_rows.py --set-n --plant-zxb > shufn_rows_zxb.h
python3 mk_shuf_rows.py --set-n --plant-op > shufn_rows_badop.h
python3 mk_simda_rows.py > simda_rows.h
python3 mk_simda_rows.py --plant > simda_rows_plant.h
python3 mk_simda_rows.py --plant-op > simda_rows_badop.h
python3 mk_simda_rows.py --set-b > simdb_rows.h
python3 mk_simda_rows.py --set-b --plant > simdb_rows_plant.h
python3 mk_simda_rows.py --set-b --plant-op > simdb_rows_badop.h
python3 mk_simda_rows.py --set-c > simdc_rows.h
python3 mk_simda_rows.py --set-c --plant > simdc_rows_plant.h
python3 mk_simda_rows.py --set-c --plant-op > simdc_rows_badop.h
python3 mk_simda_rows.py --set-d > simdd_rows.h
python3 mk_simda_rows.py --set-d --plant > simdd_rows_plant.h
python3 mk_simda_rows.py --set-d --plant-op > simdd_rows_badop.h
# D419: set E, D409's five kinds at xmm (paddsb paddusb paddusw psubsb packsswb).
python3 mk_simda_rows.py --set-e > simde_rows.h
python3 mk_simda_rows.py --set-e --plant > simde_rows_plant.h
python3 mk_simda_rows.py --set-e --plant-op > simde_rows_badop.h
# D420: set F, PHADDW and PHADDD at xmm.
python3 mk_simda_rows.py --set-f > simdf_rows.h
python3 mk_simda_rows.py --set-f --plant > simdf_rows_plant.h
python3 mk_simda_rows.py --set-f --plant-op > simdf_rows_badop.h
python3 mk_sha_rows.py > sha_rows.h
python3 mk_sha_rows.py --plant > sha_rows_plant.h
python3 mk_sha_rows.py --plant-op > sha_rows_badop.h
python3 mk_sha_rows.py --plant-wk > sha_rows_wk.h
python3 mk_aes_rows.py > aes_rows.h
python3 mk_aes_rows.py --plant > aes_rows_plant.h
python3 mk_aes_rows.py --plant-op > aes_rows_badop.h
python3 mk_aes_rows.py --plant-hi > aes_rows_hi.h
# D446: set AR, VPCLMULQDQ at VEX.256 (its own rows, functions and controls; built with -DCLMUL256 below).
python3 mk_aes_rows.py --set-y > aesy_rows.h
python3 mk_aes_rows.py --set-y --plant > aesy_rows_plant.h
python3 mk_aes_rows.py --set-y --plant-op > aesy_rows_badop.h
python3 mk_aes_rows.py --set-y --plant-hi > aesy_rows_hi.h
# D449: set AP, the vendor-approximate forms (measured by the probe, refereed by mk_bound_rows.py --check).
python3 mk_bound_rows.py > bound_rows.h
python3 mk_bound_rows.py --plant-op > bound_rows_badop.h
python3 mk_vexsil_rows.py > vexsil_rows.h
python3 mk_vexsil_rows.py --plant > vexsil_rows_plant.h
python3 mk_vexsil_rows.py --plant-op > vexsil_rows_badop.h
python3 mk_vexsil_rows.py --plant-hi > vexsil_rows_hi.h
python3 mk_vexsilb_rows.py > vexsilb_rows.h
python3 mk_vexsilb_rows.py --plant > vexsilb_rows_plant.h
python3 mk_vexsilb_rows.py --plant-op > vexsilb_rows_badop.h
python3 mk_vexsilb_rows.py --plant-hi > vexsilb_rows_hi.h
python3 mk_vexsilc_rows.py > vexsilc_rows.h
python3 mk_vexsilc_rows.py --plant > vexsilc_rows_plant.h
python3 mk_vexsilc_rows.py --plant-op > vexsilc_rows_badop.h
python3 mk_vexsilc_rows.py --plant-hi > vexsilc_rows_hi.h
python3 mk_vexsild_rows.py > vexsild_rows.h
for v in plant plant-op plant-nf plant-a0 plant-f; do
  python3 mk_vexsild_rows.py --$v > vexsild_rows_$v.h
done
python3 mk_vexsile_rows.py > vexsile_rows.h
python3 mk_vexsile_rows.py --plant > vexsile_rows_plant.h
python3 mk_vexsile_rows.py --plant-op > vexsile_rows_badop.h
python3 mk_vexsile_rows.py --plant-hi > vexsile_rows_hi.h
python3 mk_vexsilg_rows.py > vexsilg_rows.h
python3 mk_vexsilg_rows.py --plant > vexsilg_rows_plant.h
python3 mk_vexsilg_rows.py --plant-op > vexsilg_rows_badop.h
python3 mk_vexsilg_rows.py --plant-hi > vexsilg_rows_hi.h
python3 mk_vexsilk_rows.py > vexsilk_rows.h
python3 mk_vexsilk_rows.py --plant > vexsilk_rows_plant.h
python3 mk_vexsilk_rows.py --plant-op > vexsilk_rows_badop.h
python3 mk_vexsilk_rows.py --plant-hi > vexsilk_rows_hi.h
python3 mk_vexsiln_rows.py > vexsiln_rows.h
python3 mk_vexsiln_rows.py --plant > vexsiln_rows_plant.h
python3 mk_vexsiln_rows.py --plant-op > vexsiln_rows_badop.h
python3 mk_vexsiln_rows.py --plant-hi > vexsiln_rows_hi.h
python3 mk_vexsill_rows.py > vexsill_rows.h
python3 mk_vexsill_rows.py --plant > vexsill_rows_plant.h
python3 mk_vexsill_rows.py --plant-op > vexsill_rows_badop.h
python3 mk_vexsill_rows.py --plant-hi > vexsill_rows_hi.h
python3 mk_vexsilm_rows.py > vexsilm_rows.h
python3 mk_vexsilm_rows.py --plant > vexsilm_rows_plant.h
python3 mk_vexsilm_rows.py --plant-op > vexsilm_rows_badop.h
python3 mk_vexsilm_rows.py --plant-hi > vexsilm_rows_hi.h
python3 mk_vexsilf_rows.py > vexsilf_rows.h
python3 mk_vexsilf_rows.py --plant > vexsilf_rows_plant.h
python3 mk_vexsilf_rows.py --plant-op > vexsilf_rows_badop.h
python3 mk_vexsilf_rows.py --plant-hi > vexsilf_rows_hi.h
python3 mk_vexsilf_rows.py --plant-mem > vexsilf_rows_mem.h
python3 mk_vexsilo_rows.py > vexsilo_rows.h
python3 mk_vexsilo_rows.py --plant > vexsilo_rows_plant.h
python3 mk_vexsilo_rows.py --plant-op > vexsilo_rows_badop.h
python3 mk_vexsilo_rows.py --plant-zx > vexsilo_rows_zx.h
python3 mk_vexsilo_rows.py --plant-mem > vexsilo_rows_mem.h
# D417 step (c): the VEX logical shifts, set p (register count and imm8) and set q (m128 count) in one row file.
python3 mk_vexsilp_rows.py > vexsilp_rows.h
python3 mk_vexsilp_rows.py --plant > vexsilp_rows_plant.h
python3 mk_vexsilp_rows.py --plant-op > vexsilp_rows_badop.h
python3 mk_vexsilp_rows.py --plant-hi > vexsilp_rows_hi.h
# D420: set R, the VEX twins of set F (vphaddw vphaddd), register and memory.
python3 mk_vexsilr_rows.py > vexsilr_rows.h
python3 mk_vexsilr_rows.py --plant > vexsilr_rows_plant.h
python3 mk_vexsilr_rows.py --plant-op > vexsilr_rows_badop.h
python3 mk_vexsilr_rows.py --plant-hi > vexsilr_rows_hi.h
# D422: set T, the VEX twins of set E (the five saturating kinds), register and memory.
python3 mk_vexsilt_rows.py > vexsilt_rows.h
python3 mk_vexsilt_rows.py --plant > vexsilt_rows_plant.h
python3 mk_vexsilt_rows.py --plant-op > vexsilt_rows_badop.h
python3 mk_vexsilt_rows.py --plant-hi > vexsilt_rows_hi.h
# D423: set U, vpshufb at VEX.256 (register, m256) and the 0F 70 group at VEX.128/256 (one function per imm8).
python3 mk_vexsilu_rows.py > vexsilu_rows.h
python3 mk_vexsilu_rows.py --plant > vexsilu_rows_plant.h
python3 mk_vexsilu_rows.py --plant-op > vexsilu_rows_badop.h
python3 mk_vexsilu_rows.py --plant-hi > vexsilu_rows_hi.h
# D424: set V, vpermq (register and m256) and vpblendd/vpblendw at VEX.128/256 (register), one function per imm8.
python3 mk_vexsilv_rows.py > vexsilv_rows.h
python3 mk_vexsilv_rows.py --plant > vexsilv_rows_plant.h
python3 mk_vexsilv_rows.py --plant-op > vexsilv_rows_badop.h
python3 mk_vexsilv_rows.py --plant-hi > vexsilv_rows_hi.h
# D425: set W, vpbroadcastb/w/q at VEX.128/256 (register and memory) and vbroadcasti128/f128 (memory).
python3 mk_vexsilw_rows.py > vexsilw_rows.h
python3 mk_vexsilw_rows.py --plant > vexsilw_rows_plant.h
python3 mk_vexsilw_rows.py --plant-op > vexsilw_rows_badop.h
python3 mk_vexsilw_rows.py --plant-hi > vexsilw_rows_hi.h
# D426: set X, vperm2i128 and vperm2f128 (register and m256), one function per imm8.
python3 mk_vexsilx_rows.py > vexsilx_rows.h
python3 mk_vexsilx_rows.py --plant > vexsilx_rows_plant.h
python3 mk_vexsilx_rows.py --plant-op > vexsilx_rows_badop.h
# D427: set Y, PMOVZX/PMOVSX (twelve kinds) at legacy, VEX.128 and VEX.256, register and memory.
python3 mk_vexsily_rows.py > vexsily_rows.h
python3 mk_vexsily_rows.py --plant > vexsily_rows_plant.h
python3 mk_vexsily_rows.py --plant-op > vexsily_rows_badop.h
python3 mk_vexsily_rows.py --plant-hi > vexsily_rows_hi.h
# D428: set Z, the cheap remainder (vshufpd, FP unpacks, (v)movs{h,l}dup, (v)lddqu, vpalignr ymm).
python3 mk_vexsilz_rows.py > vexsilz_rows.h
python3 mk_vexsilz_rows.py --plant > vexsilz_rows_plant.h
python3 mk_vexsilz_rows.py --plant-op > vexsilz_rows_badop.h
python3 mk_vexsilz_rows.py --plant-hi > vexsilz_rows_hi.h
# D429: set AA, the VEX variable blends (vpblendvb, vblendvps, vblendvpd), one function per mask register.
python3 mk_vexsilaa_rows.py > vexsilaa_rows.h
python3 mk_vexsilaa_rows.py --plant > vexsilaa_rows_plant.h
python3 mk_vexsilaa_rows.py --plant-op > vexsilaa_rows_badop.h
python3 mk_vexsilaa_rows.py --plant-hi > vexsilaa_rows_hi.h
# D430: set AB, part A (vpsrldq/vpslldq ymm, vbroadcastss/sd, legacy pblendw, vblendps), one function per imm8.
python3 mk_vexsilab_rows.py > vexsilab_rows.h
python3 mk_vexsilab_rows.py --plant > vexsilab_rows_plant.h
python3 mk_vexsilab_rows.py --plant-op > vexsilab_rows_badop.h
python3 mk_vexsilab_rows.py --plant-hi > vexsilab_rows_hi.h
# D431: set AC, part B (vpermd/vpermps, vpermilps variable, vpackusdw, legacy packusdw), one function per shape.
python3 mk_vexsilac_rows.py > vexsilac_rows.h
python3 mk_vexsilac_rows.py --plant > vexsilac_rows_plant.h
python3 mk_vexsilac_rows.py --plant-op > vexsilac_rows_badop.h
python3 mk_vexsilac_rows.py --plant-hi > vexsilac_rows_hi.h
# D421: set S, the non-temporal stores (movntdq movntps vmovntdq vmovntps), with an expected buffer.
python3 mk_vexsils_rows.py > vexsils_rows.h
python3 mk_vexsils_rows.py --plant > vexsils_rows_plant.h
python3 mk_vexsils_rows.py --plant-op > vexsils_rows_badop.h
python3 mk_vexsils_rows.py --plant-mem > vexsils_rows_mem.h
python3 mk_vexsilh_rows.py > vexsilh_rows.h
python3 mk_vexsilh_rows.py --plant > vexsilh_rows_plant.h
python3 mk_vexsilh_rows.py --plant-op > vexsilh_rows_badop.h
python3 mk_vexsilh_rows.py --plant-hi > vexsilh_rows_hi.h
python3 mk_vexsilh_rows.py --plant-mem > vexsilh_rows_mem.h
python3 mk_vexsili_rows.py > vexsili_rows.h
python3 mk_vexsili_rows.py --plant > vexsili_rows_plant.h
python3 mk_vexsili_rows.py --plant-op > vexsili_rows_badop.h
python3 mk_vexsili_rows.py --plant-hi > vexsili_rows_hi.h
python3 mk_vexsili_rows.py --plant-mem > vexsili_rows_mem.h
python3 mk_vexsilj_rows.py > vexsilj_rows.h
python3 mk_vexsilj_rows.py --plant > vexsilj_rows_plant.h
python3 mk_vexsilj_rows.py --plant-op > vexsilj_rows_badop.h
python3 mk_vexsilj_rows.py --plant-hi > vexsilj_rows_hi.h
python3 mk_vexsilj_rows.py --plant-mem > vexsilj_rows_mem.h


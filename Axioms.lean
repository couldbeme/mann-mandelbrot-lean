module

import EtaFractal
import Solution

/-! Prints the axioms of every named theorem. Each line must list only
propext, Classical.choice, Quot.sound (Lean's three standard axioms). -/

open EtaFractal

#print axioms Symmetric.conj
#print axioms Symmetric.Cpar_sub_quarter
#print axioms Symmetric.conj_iterate
#print axioms Symmetric.Pcrit_eq
#print axioms Symmetric.area_Pcrit
#print axioms Asym.halfPlane_directionOnly
#print axioms Asym.semiconj
#print axioms Asym.scale_eq
#print axioms Asym.P_eq_scaled_Q
#print axioms Asym.area_scale
#print axioms Disc.mem_closure_neg
#print axioms Disc.not_continuousAt
#print axioms Disc.exists_switch_point
#print axioms Disc.not_topologically_conjugate
#print axioms OneD.inv_iff
#print axioms OneD.bdd_orbit_zero
#print axioms OneD.not_bdd_of_gt
#print axioms OneD.local_left
#print axioms OneD.local_right
#print axioms OneD.slopes_flip_iff
#print axioms OneD.slopes_at_pd
#print axioms OneD.cpd_lt_cmin_iff
#print axioms OneD.attracting_of_lt
#print axioms OneD.repelling_of_gt
#print axioms OneD.Lfun_eq
#print axioms OneD.Lfun_homog
#print axioms OneD.hasDerivAt_logL_ep
#print axioms OneD.hasDerivAt_logL_em
#print axioms OneD.exponents_sum
#print axioms OneD.minus_dominates
#print axioms OneD.not_power_law
#print axioms OneD.complex_restrict
#print axioms OneD.complex_restrict_iterate
#print axioms OneD.bddOrbit_real_iff
#print axioms OneD.not_attracting_at_quarter
#print axioms OneD.xplus_repelling
#print axioms OneD.sstar_factor_gap
#print axioms OneD.Lfun_factor_dominance
#print axioms OneD.cmin_factor_dominance
#print axioms OneD.Lfun_factor_dominance_iff
#print axioms OneD.cpd_eq
#print axioms OneD.g_sub_xplus
#print axioms EtaFractal.OneD.bdd_succ
#print axioms EtaFractal.OneD.not_bdd_of_gt_xp
#print axioms EtaFractal.OneD.gt_xp_of_lt_p
#print axioms EtaFractal.OneD.not_bdd_of_lt_p
#print axioms EtaFractal.OneD.bdd_of_mem_I
#print axioms EtaFractal.OneD.s1_facts
#print axioms EtaFractal.OneD.bdd_c1
#print axioms EtaFractal.OneD.c1_lt_cmin
#print axioms EtaFractal.OneD.op1_counterexample
#print axioms EtaFractal.OneD.op1_false
#print axioms EtaFractal.OneD.vertex_bdd_iff
#print axioms EtaFractal.OneD.cmin_le_iff
#print axioms EtaFractal.OneD.vertex_bdd_iff_c
#print axioms EtaFractal.OneD.vertex_bdd_iff_Icc
#print axioms EtaFractal.OneD.op1_em_one
#print axioms EtaFractal.OneD.zero_bdd_of
#print axioms EtaFractal.OneD.zero_not_bdd_top
#print axioms EtaFractal.OneD.op1_iff

-- OP1p
#print axioms EtaFractal.OneD.em_s1_gt_one
#print axioms EtaFractal.OneD.g0_lt_p_of_gt_s1
#print axioms EtaFractal.OneD.zero_not_bdd_lt_c1
#print axioms EtaFractal.OneD.bdd_zero_mem_Icc
#print axioms EtaFractal.OneD.c1_isLeast
#print axioms EtaFractal.OneD.rates_of_gt_sstar
-- OP2
#print axioms EtaFractal.OneD.capture_step
#print axioms EtaFractal.OneD.monotone_capture
#print axioms EtaFractal.OneD.bdd_of_monotone_capture
#print axioms EtaFractal.OneD.bdd_zero_of_nonneg
#print axioms EtaFractal.OneD.cmin_pos_iff
#print axioms EtaFractal.OneD.band_contains_Ico
#print axioms EtaFractal.OneD.s1_gt_spd_iff
#print axioms EtaFractal.OneD.c1_lt_cpd_iff
#print axioms EtaFractal.OneD.bdd_below_cpd_example
#print axioms EtaFractal.OneD.g_reflect
-- OP3
#print axioms EtaFractal.OP3.local_identity
#print axioms EtaFractal.OP3.im_mu_pos
#print axioms EtaFractal.OP3.cot_arg_strict_anti
#print axioms EtaFractal.OP3.at_most_one_hit
#print axioms EtaFractal.OP3.run_length
#print axioms EtaFractal.OP3.Ek_cancel
#print axioms EtaFractal.OP3.Ek_sign_iff
-- OP4
#print axioms EtaFractal.OP4.halfPlane_zero
#print axioms EtaFractal.OP4.dd_zt
#print axioms EtaFractal.OP4.tie_step
#print axioms EtaFractal.OP4.left_step
#print axioms EtaFractal.OP4.step_bound
#print axioms EtaFractal.OP4.escape
#print axioms EtaFractal.OP4.quad_iter_succ
#print axioms EtaFractal.OP4.quad_escape
#print axioms EtaFractal.OP4.mandelbrot_mem_iff
#print axioms EtaFractal.OP4.continuous_quad_iter
#print axioms EtaFractal.OP4.isCompact_mandelbrot
#print axioms EtaFractal.OP4.not_homeomorph_of_not_isClosed
#print axioms EtaFractal.OP4.ne_affine_image_of_not_isClosed
#print axioms EtaFractal.OP4.op4_of_not_isClosed
#print axioms EtaFractal.OP4.I_mem
#print axioms EtaFractal.OP4.neg_two_mem
#print axioms EtaFractal.OP4.one_not_mem
#print axioms EtaFractal.OP4.reflection_not_symmetry
#print axioms EtaFractal.OP4.not_isPreconnected_of_loop
#print axioms EtaFractal.OP4.closure_misses_circle
#print axioms EtaFractal.OP4.not_homeomorph_of_not_isPreconnected
#print axioms EtaFractal.OP4.ne_affine_image_of_not_isPreconnected
#print axioms EtaFractal.OP4.loop_disconnects
-- OP4Slice
#print axioms EtaFractal.OP4.slice_mem
#print axioms EtaFractal.OP4.minus_one_mem_quarter
-- OP5
#print axioms EtaFractal.OP5.dimH_le_two
#print axioms EtaFractal.OP5.one_le_dimH_frontier
#print axioms EtaFractal.OP5.step_eq
#print axioms EtaFractal.OP5.norm_step_ge_z
#print axioms EtaFractal.OP5.norm_step_ge_c
#print axioms EtaFractal.OP5.G_lower_z
#print axioms EtaFractal.OP5.G_lower_c
#print axioms EtaFractal.OP5.G_escape_step
#print axioms EtaFractal.OP5.G_escape_iter
#print axioms EtaFractal.OP5.G_escape_iter_lam
#print axioms EtaFractal.OP5.not_bdd_of_escape_lam
#print axioms EtaFractal.OP5.Pset_bounded
#print axioms EtaFractal.OP5.ball_subset_Pset
#print axioms EtaFractal.OP5.dimH_frontier_zero_start
#print axioms EtaFractal.OP5.dimH_frontier_crit_start
#print axioms EtaFractal.OP5.σHomeo_apply
#print axioms EtaFractal.OP5.dimH_frontier_scale

-- The compared declarations of Solution.lean (comparator.json)
#print axioms MannMandelbrot.homogeneity
#print axioms MannMandelbrot.area_scaling
#print axioms MannMandelbrot.discontinuous_on_switching_line
#print axioms MannMandelbrot.not_topologically_conjugate
#print axioms MannMandelbrot.invariant_interval_iff
#print axioms MannMandelbrot.vertex_orbit_bounded_iff
#print axioms MannMandelbrot.orbit_zero_bounded_set_eq_iff
#print axioms MannMandelbrot.orbit_zero_least_parameter

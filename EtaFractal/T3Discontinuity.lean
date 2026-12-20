module

public import EtaFractal.T2Homogeneity

@[expose] public section

/-!
# T3. The asymmetric complex map is discontinuous on the switching line, hence not topologically
conjugate to any continuous map  (PROOFS.md §4, lines 253–264)

PROOFS.md lines 255–259: "Take a point z on the switching set S = {Re(e^{−iθ}d) = 0} with d ≠ 0 ... The one-sided
limits of F at z are z + η+d and z + η−d, which differ by (η+ − η−)d ≠ 0. So for η+ ≠ η−, F is discontinuous at every
point of S except the two fixed points, where d = 0."
PROOFS.md lines 261–263: "If h∘F = P∘h with h a homeomorphism of the plane and P any continuous map ..., then
F = h^{−1}∘P∘h is continuous. That is a contradiction. So F is not topologically conjugate ... to any quadratic
polynomial or any continuous map."

The rule convention is the one of PROOFS.md line 10: η+ when Re(e^{−iθ}d) ≥ 0 (ties go to η+).
-/

namespace EtaFractal.Disc

open Complex Filter Topology Classical
open EtaFractal.Asym

/-- Every point of the switching line `Re(e^{−iθ} d) = 0` is a limit of points with `Re(e^{−iθ} d) < 0`.
(No hypothesis `d ≠ 0` is needed here.) -/
theorem mem_closure_neg (θ : ℝ) (c z0 : ℂ) (hS : (exp (-(θ : ℂ) * I) * dd c z0).re = 0) :
    z0 ∈ closure {z | (exp (-(θ : ℂ) * I) * dd c z).re < 0} := by
  set e := exp ((θ : ℂ) * I) with he_def
  set e' := exp (-(θ : ℂ) * I) with he'_def
  have hee : e' * e = 1 := by
    rw [he_def, he'_def, ← exp_add, show -(θ : ℂ) * I + θ * I = 0 by ring, exp_zero]
  have hne : ‖e‖ = 1 := norm_exp_ofReal_mul_I θ
  by_cases ha : 2 * z0 - 1 = 0
  · -- critical point on the line: approach along a square-root path
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self (-e)
    let p : ℝ → ℂ := fun ε => z0 + (Real.sqrt ε : ℂ) * u
    have hp : Tendsto p (𝓝[>] 0) (𝓝 z0) := by
      have hc : Continuous p := by fun_prop
      have := hc.tendsto 0
      simp only [p, Real.sqrt_zero, ofReal_zero, zero_mul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hp ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : (0 : ℝ) < ε := hε
    have hsq : ((Real.sqrt ε : ℂ)) ^ 2 = (ε : ℂ) := by
      rw [← ofReal_pow, Real.sq_sqrt hε.le]
    have h1 : dd c (p ε) = dd c z0 + (2 * z0 - 1) * ((Real.sqrt ε : ℂ) * u)
        + ((Real.sqrt ε : ℂ)) ^ 2 * (u * u) := by
      simp only [p, dd]; ring
    rw [ha, hsq, ← hu] at h1
    have h2 : e' * dd c (p ε) = e' * dd c z0 - (ε : ℂ) * (e' * e) := by rw [h1]; ring
    rw [hee] at h2
    show (e' * dd c (p ε)).re < 0
    rw [h2, sub_re, hS, mul_one, ofReal_re]
    linarith
  · -- generic point: approach along a straight line
    set a := 2 * z0 - 1 with ha_def
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    let p : ℝ → ℂ := fun ε => z0 - (ε : ℂ) * e / a
    have hp : Tendsto p (𝓝[>] 0) (𝓝 z0) := by
      have hc : Continuous p := by fun_prop
      have := hc.tendsto 0
      simp only [p, ofReal_zero, zero_mul, zero_div, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hp ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ‖a‖ ^ 2 by positivity)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    have h1 : dd c (p ε) = dd c z0 - (ε : ℂ) * e + ((ε ^ 2 : ℝ) : ℂ) * (e ^ 2 / a ^ 2) := by
      simp only [p, dd]; push_cast; field_simp; ring
    have h2 : e' * dd c (p ε) = e' * dd c z0 - (ε : ℂ) * (e' * e)
        + ((ε ^ 2 : ℝ) : ℂ) * ((e' * e) * e / a ^ 2) := by rw [h1]; ring
    rw [hee] at h2
    show (e' * dd c (p ε)).re < 0
    rw [h2, add_re, sub_re, hS, mul_one, ofReal_re, re_ofReal_mul, one_mul]
    have hX : (e / a ^ 2).re ≤ 1 / ‖a‖ ^ 2 := by
      calc (e / a ^ 2).re ≤ ‖e / a ^ 2‖ := re_le_norm _
        _ = 1 / ‖a‖ ^ 2 := by rw [norm_div, norm_pow, hne]
    have hq : ε / ‖a‖ ^ 2 < 1 := (div_lt_one (by positivity)).2 hε1
    have h3 : ε ^ 2 * (e / a ^ 2).re ≤ ε * (ε / ‖a‖ ^ 2) := by
      calc ε ^ 2 * (e / a ^ 2).re ≤ ε ^ 2 * (1 / ‖a‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ = ε * (ε / ‖a‖ ^ 2) := by ring
    nlinarith

/-- **§4, discontinuity.** For `η+ ≠ η−`, `F` is discontinuous at every point of the switching line
`S = {Re(e^{−iθ} d) = 0}` where `d ≠ 0`. -/
theorem not_continuousAt (θ : ℝ) (ep em c z0 : ℂ) (hne : ep ≠ em)
    (hS : (exp (-(θ : ℂ) * I) * dd c z0).re = 0) (hd : dd c z0 ≠ 0) :
    ¬ ContinuousAt (Fa (halfPlane θ) ep em c) z0 := by
  intro hF
  have hcl := mem_closure_neg θ c z0 hS
  haveI : (𝓝[{z | (exp (-(θ : ℂ) * I) * dd c z).re < 0}] z0).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp hcl
  have h1 := (hF.tendsto).mono_left
    (nhdsWithin_le_nhds (s := {z | (exp (-(θ : ℂ) * I) * dd c z).re < 0}))
  let Fm : ℂ → ℂ := fun z => z + em * dd c z
  have hFm : Continuous Fm := by simp only [Fm, dd]; fun_prop
  have h2 := ((hFm.tendsto z0).mono_left
    (nhdsWithin_le_nhds (s := {z | (exp (-(θ : ℂ) * I) * dd c z).re < 0})))
  have heq : Fa (halfPlane θ) ep em c
      =ᶠ[𝓝[{z | (exp (-(θ : ℂ) * I) * dd c z).re < 0}] z0] Fm := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : ¬ halfPlane θ (dd c z) := by unfold halfPlane; exact not_le.mpr hz
    simp only [Fa, Fm, if_neg hz']
  have h3 := tendsto_nhds_unique (h1.congr' heq) h2
  have hz0 : halfPlane θ (dd c z0) := by unfold halfPlane; rw [hS]
  simp only [Fa, Fm, if_pos hz0] at h3
  have h4 : (ep - em) * dd c z0 = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact hne (sub_eq_zero.mp h)
  · exact hd h

/-- The switching line always contains a point with `d ≠ 0` (for every `c` and `θ`). -/
theorem exists_switch_point (θ : ℝ) (c : ℂ) :
    ∃ z0, (exp (-(θ : ℂ) * I) * dd c z0).re = 0 ∧ dd c z0 ≠ 0 := by
  set D := I * exp ((θ : ℂ) * I)
  obtain ⟨q, hq⟩ := IsAlgClosed.exists_eq_mul_self (1 - 4 * (c - D))
  have hdz : dd c ((1 + q) / 2) = D := by
    unfold dd; linear_combination (1 / 4 : ℂ) * hq.symm
  refine ⟨(1 + q) / 2, ?_, ?_⟩
  · rw [hdz]
    have : exp (-(θ : ℂ) * I) * D = I := by
      simp only [D]
      rw [show exp (-(θ : ℂ) * I) * (I * exp ((θ : ℂ) * I))
          = I * (exp (-(θ : ℂ) * I) * exp ((θ : ℂ) * I)) by ring, ← exp_add,
        show -(θ : ℂ) * I + θ * I = 0 by ring, exp_zero, mul_one]
    rw [this, I_re]
  · rw [hdz]; exact mul_ne_zero I_ne_zero (exp_ne_zero _)

/-- **§4, non-conjugacy.** For `η+ ≠ η−` the asymmetric map is not topologically conjugate to any
continuous self-map of the plane (in particular to no quadratic polynomial), for every `c` and `θ`. -/
theorem not_topologically_conjugate (θ : ℝ) (ep em c : ℂ) (hne : ep ≠ em) :
    ¬ ∃ (h : ℂ ≃ₜ ℂ) (P : ℂ → ℂ), Continuous P ∧ ∀ z, h (Fa (halfPlane θ) ep em c z) = P (h z) := by
  rintro ⟨h, P, hP, hconj⟩
  have hF : Fa (halfPlane θ) ep em c = h.symm ∘ P ∘ h := by
    funext z; simp [← hconj z]
  have hcont : Continuous (Fa (halfPlane θ) ep em c) := by
    rw [hF]; exact h.symm.continuous.comp (hP.comp h.continuous)
  obtain ⟨z0, hS, hd⟩ := exists_switch_point θ c
  exact not_continuousAt θ ep em c z0 hne hS hd hcont.continuousAt

end EtaFractal.Disc

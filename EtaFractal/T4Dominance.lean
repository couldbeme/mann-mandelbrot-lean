module

public import EtaFractal.T4Stability
public import EtaFractal.T2Homogeneity

@[expose] public section

/-!
# T4 (continued). η− dominance of the invariant-interval length L (PROOFS.md §3f, lines 196–208),
the link between the real map and the complex map on the real line (PROOFS.md l.134),
"x+ always repels" (PROOFS.md l.183) and the endpoint s = 0 of §3e.

PROOFS.md l.197–203: "L = 1/4 − c_min = s*²/4 = η+^{−2}(1/r + 2/√r)²/4. It is homogeneous of degree −2 but is not a
power law. With ρ = √r = √(η−/η+), the local exponents are ∂log L/∂log η+ = −2ρ/(1 + 2ρ),
∂log L/∂log η− = −2(1 + ρ)/(1 + 2ρ). They sum to −2. The η− exponent is larger in magnitude at every ratio".

Formalized: the local exponents are the derivatives of `t ↦ log L(e^t, η−)` at `t = log η+` and of
`t ↦ log L(η+, e^t)` at `t = log η−` (`HasDerivAt`), with exactly these closed forms; they sum to −2; and
`|∂log L/∂log η+| < |∂log L/∂log η−|` for all η± > 0. "Not a power law": no `A η+^p η−^q` equals L on all η± > 0.
-/

namespace EtaFractal.OneD

open Real Filter Topology

/-- `L = s*²/4`, the length of `[c_min, 1/4]`. -/
noncomputable def Lfun (ep em : ℝ) : ℝ := (1 / em + 2 / Real.sqrt (ep * em)) ^ 2 / 4

theorem Lfun_eq (ep em : ℝ) : Lfun ep em = 1 / 4 - cmin ep em := by unfold Lfun cmin; ring

/-- Homogeneity of degree −2. -/
theorem Lfun_homog (ep em k : ℝ) (hep : 0 < ep) (hem : 0 < em) (hk : 0 < k) :
    Lfun (k * ep) (k * em) = Lfun ep em / k ^ 2 := by
  unfold Lfun
  have : Real.sqrt (k * ep * (k * em)) = k * Real.sqrt (ep * em) := by
    rw [show k * ep * (k * em) = k ^ 2 * (ep * em) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hk.le]
  rw [this]
  have hq : 0 < Real.sqrt (ep * em) := Real.sqrt_pos.2 (mul_pos hep hem)
  field_simp

lemma sqrt_ratio (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    Real.sqrt (em / ep) = Real.sqrt (ep * em) / ep := by
  rw [show em / ep = (ep * em) / ep ^ 2 by field_simp, Real.sqrt_div (by positivity),
    Real.sqrt_sq hep.le]

/-- **§3f.** `∂log L/∂log η+ = −2ρ/(1 + 2ρ)`, `ρ = √(η−/η+)`. -/
theorem hasDerivAt_logL_ep (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    HasDerivAt (fun t => Real.log (Lfun (Real.exp t) em))
      (-2 * Real.sqrt (em / ep) / (1 + 2 * Real.sqrt (em / ep))) (Real.log ep) := by
  set x0 := Real.log ep
  have hx : Real.exp x0 = ep := Real.exp_log hep
  have hq0 : 0 < Real.sqrt (ep * em) := Real.sqrt_pos.2 (mul_pos hep hem)
  have h1 : HasDerivAt (fun t => Real.exp t * em) (Real.exp x0 * em) x0 :=
    (Real.hasDerivAt_exp x0).mul_const em
  have hne1 : Real.exp x0 * em ≠ 0 := by rw [hx]; positivity
  have h2 := h1.sqrt hne1
  have hne2 : Real.sqrt (Real.exp x0 * em) ≠ 0 := by rw [hx]; exact hq0.ne'
  have h3 := h2.inv hne2
  have h4 := (h3.const_mul 2).const_add (1 / em)
  have h5 := (h4.pow 2).div_const 4
  have hne5 : (1 / em + 2 * (Real.sqrt (Real.exp x0 * em))⁻¹) ^ 2 / 4 ≠ 0 := by
    rw [hx]; positivity
  have h6 := h5.log hne5
  have hfun : (fun t => Real.log (Lfun (Real.exp t) em))
      = (fun t => Real.log ((1 / em + 2 * (Real.sqrt (Real.exp t * em))⁻¹) ^ 2 / 4)) := by
    funext t; unfold Lfun; rw [div_eq_mul_inv 2]
  rw [hfun]
  refine h6.congr_deriv ?_
  simp only [Pi.inv_apply, Pi.add_apply, Pi.pow_apply, hx, sqrt_ratio ep em hep hem]
  generalize hq : Real.sqrt (ep * em) = q at *
  have hqq : q ^ 2 = ep * em := by rw [← hq]; exact Real.sq_sqrt (by positivity)
  have hep' : ep = q ^ 2 / em := by field_simp; linarith
  subst hep'
  have hqne : q ≠ 0 := hq0.ne'
  have hemne : em ≠ 0 := hem.ne'
  field_simp
  ring_nf
  (try field_simp)
  (try ring)

/-- **§3f.** `∂log L/∂log η− = −2(1 + ρ)/(1 + 2ρ)`, `ρ = √(η−/η+)`. -/
theorem hasDerivAt_logL_em (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    HasDerivAt (fun t => Real.log (Lfun ep (Real.exp t)))
      (-2 * (1 + Real.sqrt (em / ep)) / (1 + 2 * Real.sqrt (em / ep))) (Real.log em) := by
  set x0 := Real.log em
  have hx : Real.exp x0 = em := Real.exp_log hem
  have hq0 : 0 < Real.sqrt (ep * em) := Real.sqrt_pos.2 (mul_pos hep hem)
  have h0 : HasDerivAt (fun t => (Real.exp t)⁻¹) (-(Real.exp x0) / Real.exp x0 ^ 2) x0 :=
    (Real.hasDerivAt_exp x0).inv (Real.exp_pos x0).ne'
  have h1 : HasDerivAt (fun t => ep * Real.exp t) (ep * Real.exp x0) x0 :=
    (Real.hasDerivAt_exp x0).const_mul ep
  have hne1 : ep * Real.exp x0 ≠ 0 := by rw [hx]; positivity
  have h2 := h1.sqrt hne1
  have hne2 : Real.sqrt (ep * Real.exp x0) ≠ 0 := by rw [hx]; exact hq0.ne'
  have h3 := h2.inv hne2
  have h4 := h0.add (h3.const_mul 2)
  have h5 := (h4.pow 2).div_const 4
  have hne5 : ((Real.exp x0)⁻¹ + 2 * (Real.sqrt (ep * Real.exp x0))⁻¹) ^ 2 / 4 ≠ 0 := by
    rw [hx]; positivity
  have h6 := h5.log hne5
  have hfun : (fun t => Real.log (Lfun ep (Real.exp t)))
      = (fun t => Real.log (((Real.exp t)⁻¹ + 2 * (Real.sqrt (ep * Real.exp t))⁻¹) ^ 2 / 4)) := by
    funext t; unfold Lfun; rw [div_eq_mul_inv 2, one_div]
  rw [hfun]
  refine h6.congr_deriv ?_
  simp only [Pi.inv_apply, Pi.add_apply, Pi.pow_apply, hx, sqrt_ratio ep em hep hem]
  generalize hq : Real.sqrt (ep * em) = q at *
  have hqq : q ^ 2 = ep * em := by rw [← hq]; exact Real.sq_sqrt (by positivity)
  have hep' : ep = q ^ 2 / em := by field_simp; linarith
  subst hep'
  have hqne : q ≠ 0 := hq0.ne'
  have hemne : em ≠ 0 := hem.ne'
  field_simp
  ring_nf
  (try field_simp)
  (try ring)

/-- The two exponents sum to −2 (Euler's relation for degree −2). -/
theorem exponents_sum (ρ : ℝ) (hρ : 0 ≤ ρ) :
    -2 * ρ / (1 + 2 * ρ) + -2 * (1 + ρ) / (1 + 2 * ρ) = -2 := by
  field_simp; ring

/-- **§3f, η− dominance of L.** At every `(η+, η−)` with both positive, the log-log derivative of L in η− is
larger in magnitude than the one in η+. -/
theorem minus_dominates (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    |deriv (fun t => Real.log (Lfun (Real.exp t) em)) (Real.log ep)|
      < |deriv (fun t => Real.log (Lfun ep (Real.exp t))) (Real.log em)| := by
  rw [(hasDerivAt_logL_ep ep em hep hem).deriv, (hasDerivAt_logL_em ep em hep hem).deriv]
  set ρ := Real.sqrt (em / ep)
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hd : 0 < 1 + 2 * ρ := by linarith
  rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd.le),
    neg_lt_neg_iff, div_lt_div_iff_of_pos_right hd]
  linarith

/-- **§3f, "not a power law".** No `A η+^p η−^q` equals L for all η± > 0. -/
theorem not_power_law : ¬ ∃ A p q : ℝ, ∀ ep em : ℝ, 0 < ep → 0 < em →
    Lfun ep em = A * ep ^ p * em ^ q := by
  rintro ⟨A, p, q, h⟩
  have s1 : Real.sqrt (1 * 1) = 1 := by norm_num
  have s4 : Real.sqrt (1 * 4) = 2 := by
    rw [show (1 : ℝ) * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have s16 : Real.sqrt (1 * 16) = 4 := by
    rw [show (1 : ℝ) * 16 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := h 1 1 one_pos one_pos
  have h4 := h 1 4 one_pos (by norm_num)
  have h16 := h 1 16 one_pos (by norm_num)
  unfold Lfun at h1 h4 h16
  rw [s1] at h1; rw [s4] at h4; rw [s16] at h16
  simp only [Real.one_rpow, mul_one] at h1 h4 h16
  have e16 : (16 : ℝ) ^ q = ((4 : ℝ) ^ q) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num)]
    norm_num
  have h1' : A = 9 / 4 := by norm_num at h1; linarith
  rw [h1'] at h4 h16
  rw [e16] at h16
  norm_num at h4 h16
  nlinarith [h4, h16]

/-! ### The real map is the complex map on the real line (PROOFS.md l.134) -/

/-- For real `c`, rates and start, the complex map with the rule `Re(d) ≥ 0` (θ = 0) restricted to ℝ is `g`. -/
theorem complex_restrict (ep em c x : ℝ) :
    Asym.Fa (Asym.halfPlane 0) ep em c x = (g ep em c x : ℂ) := by
  unfold Asym.Fa Asym.halfPlane Asym.dd g
  have hre : (Complex.exp (-((0 : ℝ) : ℂ) * Complex.I) * ((x : ℂ) ^ 2 + c - x)).re = x ^ 2 + c - x := by
    simp [Complex.ofReal_zero]
    norm_cast
  by_cases hd : 0 ≤ x ^ 2 + c - x
  · rw [if_pos (by rw [hre]; exact hd), if_pos hd]; push_cast; ring
  · rw [if_neg (by rw [hre]; exact hd), if_neg hd]; push_cast; ring

theorem complex_restrict_iterate (ep em c x : ℝ) (n : ℕ) :
    (Asym.Fa (Asym.halfPlane 0) ep em c)^[n] x = ((g ep em c)^[n] x : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, complex_restrict]

/-- Bounded real orbit ⟺ bounded complex orbit from the same real start. -/
theorem bddOrbit_real_iff (ep em c x : ℝ) :
    BddOrbit (g ep em c) x ↔ BddOrbit (Asym.Fa (Asym.halfPlane 0) ep em c) x := by
  unfold BddOrbit
  simp only [complex_restrict_iterate, Complex.norm_real]

/-! ### Endpoint s = 0 of §3e, and x+ (PROOFS.md l.183) -/

/-- At `c = 1/4` (`s = 0`) the fixed point `1/2` is not attracting: `g(x) ≥ x`, so points to the right never return. -/
theorem not_attracting_at_quarter (ep em : ℝ) (hep : 0 < ep) :
    ¬ Attracting (g ep em (1 / 4)) (1 / 2) := by
  rintro ⟨δ, hδ, h⟩
  have hge : ∀ y, y ≤ g ep em (1 / 4) y := by
    intro y
    have hd : 0 ≤ y ^ 2 + 1 / 4 - y := by nlinarith [sq_nonneg (y - 1 / 2)]
    unfold g; rw [if_pos hd]; nlinarith
  set x := 1 / 2 + δ / 2 with hxdef
  have hx : |x - 1 / 2| < δ := by
    rw [show x - 1 / 2 = δ / 2 by ring, abs_of_pos (by positivity)]; linarith
  have hmono : ∀ n, x ≤ (g ep em (1 / 4))^[n] x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hge _)
  have hlim := h x hx
  have : x ≤ 1 / 2 := ge_of_tendsto hlim (Eventually.of_forall hmono)
  linarith [hxdef]

lemma g_sub_xplus (ep em s x : ℝ) :
    g ep em ((1 - s ^ 2) / 4) x - (1 + s) / 2
      = (x - (1 + s) / 2) * (1 + (if 0 ≤ x ^ 2 + (1 - s ^ 2) / 4 - x then ep else em)
          * (x - (1 - s) / 2)) := by
  unfold g; split_ifs <;> ring

/-- **§3e, x+.** For `s > 0`, the fixed point `x+ = (1 + s)/2` is repelling. -/
theorem xplus_repelling (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 < s) :
    Repelling (g ep em ((1 - s ^ 2) / 4)) ((1 + s) / 2) := by
  set κ := 1 + min ep em * s / 2 with hκ
  have hmin : 0 < min ep em := lt_min hep hem
  have hκ1 : 1 < κ := by have : 0 < min ep em * s / 2 := by positivity
                         linarith
  have step : ∀ x, |x - (1 + s) / 2| < s / 2 → κ * |x - (1 + s) / 2|
      ≤ |g ep em ((1 - s ^ 2) / 4) x - (1 + s) / 2| := by
    intro x hx
    rw [g_sub_xplus, abs_mul]
    have hxm : s / 2 < x - (1 - s) / 2 := by
      have := neg_abs_le (x - (1 + s) / 2); linarith
    have hfac : κ ≤ 1 + (if 0 ≤ x ^ 2 + (1 - s ^ 2) / 4 - x then ep else em) * (x - (1 - s) / 2) := by
      split_ifs
      · nlinarith [min_le_left ep em]
      · nlinarith [min_le_right ep em]
    rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + (if 0 ≤ x ^ 2 + (1 - s ^ 2) / 4 - x then ep else em)
          * (x - (1 - s) / 2))]
    nlinarith [abs_nonneg (x - (1 + s) / 2)]
  refine ⟨s / 2, by positivity, fun x hxne hx => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hv0 : 0 < |x - (1 + s) / 2| := abs_pos.mpr (sub_ne_zero.mpr hxne)
  have grow : ∀ n, κ ^ n * |x - (1 + s) / 2|
      ≤ |(g ep em ((1 - s ^ 2) / 4))^[n] x - (1 + s) / 2| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have := step _ (hcon n)
      nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ κ by linarith)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (s / 2 / |x - (1 + s) / 2|) hκ1
  rw [div_lt_iff₀ hv0] at hn
  linarith [grow n, hcon n]

/-! ### Finite-factor dominance (corollary of §3f)

Slowing the rate η− by a factor `0 < k < 1` widens `[c_min, 1/4]` (the range of c on which I is invariant) strictly more
than slowing the rate η+ by the same factor: `L(η+, k η−) > L(k η+, η−)`. With
`s*(a, b) = 1/b + 2/√(a b)`, the cross term `2/√(a b)` is the same for both rescalings, so
`s*(η+, k η−) − s*(k η+, η−) = (1/k − 1)/η− > 0`. No constraint on the rates beyond positivity is needed for
this statement about L (the length of the range of c on which I is invariant, §3c). Lean proves the
inequality fails for every `k ≥ 1` (`Lfun_factor_dominance_iff`). -/

/-- The cross term is unchanged when either rate is rescaled by `k`. -/
lemma sstar_factor_gap (ep em k : ℝ) (hem : 0 < em) (hk : 0 < k) :
    (1 / (k * em) + 2 / Real.sqrt (ep * (k * em))) - (1 / em + 2 / Real.sqrt (k * ep * em))
      = (1 / k - 1) / em := by
  rw [show k * ep * em = ep * (k * em) by ring]
  field_simp
  ring

/-- **Finite-factor dominance.** For all `η+, η− > 0` and `0 < k < 1`,
`L(k η+, η−) < L(η+, k η−)`. -/
theorem Lfun_factor_dominance (ep em k : ℝ) (hep : 0 < ep) (hem : 0 < em) (hk0 : 0 < k)
    (hk1 : k < 1) :
    Lfun (k * ep) em < Lfun ep (k * em) := by
  have hgap := sstar_factor_gap ep em k hem hk0
  have hpos : 0 < (1 / k - 1) / em := by
    apply div_pos _ hem
    rw [sub_pos, lt_one_div one_pos hk0, div_one]; exact hk1
  unfold Lfun
  set a := 1 / em + 2 / Real.sqrt (k * ep * em)
  set b := 1 / (k * em) + 2 / Real.sqrt (ep * (k * em))
  have ha : 0 ≤ a := by positivity
  have hab : a < b := by linarith
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  linarith

/-- The same in terms of `c_min = 1/4 − L`: slowing η− by `k` lowers `c_min` further than slowing η+
by `k`. -/
theorem cmin_factor_dominance (ep em k : ℝ) (hep : 0 < ep) (hem : 0 < em) (hk0 : 0 < k)
    (hk1 : k < 1) :
    cmin ep (k * em) < cmin (k * ep) em := by
  have h := Lfun_factor_dominance ep em k hep hem hk0 hk1
  rw [Lfun_eq, Lfun_eq] at h
  linarith

/-- Exact range: for every `k > 0`, `L(k η+, η−) < L(η+, k η−)` holds if and only if `k < 1`. -/
theorem Lfun_factor_dominance_iff (ep em k : ℝ) (hep : 0 < ep) (hem : 0 < em) (hk0 : 0 < k) :
    Lfun (k * ep) em < Lfun ep (k * em) ↔ k < 1 := by
  refine ⟨fun h => ?_, Lfun_factor_dominance ep em k hep hem hk0⟩
  by_contra hk1
  push_neg at hk1
  have hgap := sstar_factor_gap ep em k hem hk0
  have hnp : (1 / k - 1) / em ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ hem.le
    rw [sub_nonpos, div_le_one hk0]; exact hk1
  unfold Lfun at h
  set a := 1 / em + 2 / Real.sqrt (k * ep * em)
  set b := 1 / (k * em) + 2 / Real.sqrt (ep * (k * em))
  have hb : 0 ≤ b := by positivity
  have hba : b ≤ a := by linarith
  have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
  linarith

end EtaFractal.OneD

module

public import EtaFractal.OP1

@[expose] public section

/-!
# Open Problem OP1′: machine-checked parts (preprint/op/OP1p/PROOF-OP1p.md)

Notation as in `EtaFractal.OP1`: `c = (1 − s²)/4`, `x∓ = (1 ∓ s)/2`, `p' = x− − 1/ep`, `I = [p', x+]`,
`s1 = (1 + √((1 − em)² + 4 em/ep))/em`, `c1 = (1 − s1²)/4`.

* `em_s1_gt_one`, `g0_lt_p_of_gt_s1`, `zero_not_bdd_lt_c1` : for `c < c1` the first step already lands left of
  `p'`, so the orbit of 0 is unbounded (all rates).
* `bdd_zero_mem_Icc`, `c1_isLeast` : the bounded set of the orbit of 0 lies in `[c1, 1/4]`, and `c1` is its least
  element. So the exceptional set `E` lies in `[c1, c_min)` and contains `c1`.
* `rates_of_gt_sstar` : for `em ≤ 4 ep` and `s > s*`: `ep s > 1`, `em s > 1`, `s > 1/ep + 1/em` and
  `(1 − ep s)(1 − em s) > 1`. These are the inequalities on which the measure-zero argument for the
  non-escaping set rests (both one-sided slopes at `x−` negative, product above 1). The analytic part of that
  argument (Koebe distortion) is a paper proof and is not formalised here.
-/

namespace EtaFractal.OneD

/-- `em · s1 > 1` for all positive rates. -/
lemma em_s1_gt_one (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) : 1 < em * s1 ep em := by
  have hA : 0 < (1 - em) ^ 2 + 4 * em / ep := by positivity
  have hr : 0 < Real.sqrt ((1 - em) ^ 2 + 4 * em / ep) := Real.sqrt_pos.2 hA
  have e : em * s1 ep em = 1 + Real.sqrt ((1 - em) ^ 2 + 4 * em / ep) := by
    unfold s1; field_simp
  rw [e]; linarith

/-- For `s > s1`: `g(0) = em·c < p'`, i.e. `em (1 − s²)/4 < (1 − s)/2 − 1/ep`. -/
lemma g0_lt_p_of_gt_s1 (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : s1 ep em < s) :
    em * ((1 - s ^ 2) / 4) < (1 - s) / 2 - 1 / ep := by
  obtain ⟨_, hid⟩ := s1_facts ep em hep hem
  have hgt := em_s1_gt_one ep em hep hem
  have hlt : em * s1 ep em < em * s := mul_lt_mul_of_pos_left hs hem
  have hQ : 0 < em * s ^ 2 - 2 * s + (2 - em - 4 / ep) := by
    have e : em * s ^ 2 - 2 * s + (2 - em - 4 / ep) =
        (em * s1 ep em ^ 2 - 2 * s1 ep em + (2 - em - 4 / ep)) +
          (s - s1 ep em) * (em * s + em * s1 ep em - 2) := by ring
    rw [e, hid, zero_add]
    apply mul_pos <;> linarith
  have e2 : (1 - s) / 2 - 1 / ep - em * ((1 - s ^ 2) / 4) =
      (em * s ^ 2 - 2 * s + (2 - em - 4 / ep)) / 4 := by
    field_simp; ring
  have : 0 < (1 - s) / 2 - 1 / ep - em * ((1 - s ^ 2) / 4) := by rw [e2]; positivity
  linarith

/-- **Below `c1` the orbit of 0 escapes** (all positive rates). -/
theorem zero_not_bdd_lt_c1 (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) (hc : c < c1 ep em) :
    ¬ BddOrbit (g ep em c) 0 := by
  intro hb
  obtain ⟨h1, _⟩ := s1_facts ep em hep hem
  have hpos : 0 ≤ 1 - 4 * c := by unfold c1 at hc; nlinarith [sq_nonneg (s1 ep em)]
  set s := Real.sqrt (1 - 4 * c) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - 4 * c := Real.sq_sqrt hpos
  have hceq : c = (1 - s ^ 2) / 4 := by rw [hs2]; ring
  have hss : s1 ep em < s := by
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ hs0 h 2
    unfold c1 at hc
    linarith
  have hb' : BddOrbit (g ep em ((1 - s ^ 2) / 4)) 0 := by rw [← hceq]; exact hb
  have hg0 : g ep em ((1 - s ^ 2) / 4) 0 = em * ((1 - s ^ 2) / 4) := by
    have hneg : ¬ (0 ≤ (0 : ℝ) ^ 2 + (1 - s ^ 2) / 4 - 0) := by
      push_neg; nlinarith [mul_pos (by linarith : (0:ℝ) < s - 1) (by linarith : (0:ℝ) < s + 1)]
    unfold g; rw [if_neg hneg]; ring
  exact not_bdd_of_lt_p ep em s _ hep hs0
    (by rw [hg0]; exact g0_lt_p_of_gt_s1 ep em s hep hem hss) (bdd_succ hb')

/-- The bounded set of the orbit of 0 lies in `[c1, 1/4]`. -/
theorem bdd_zero_mem_Icc (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) (h : BddOrbit (g ep em c) 0) :
    c ∈ Set.Icc (c1 ep em) (1 / 4) := by
  constructor
  · by_contra h'
    push_neg at h'
    exact zero_not_bdd_lt_c1 ep em c hep hem h' h
  · by_contra h'
    push_neg at h'
    exact not_bdd_of_gt ep em c 0 hep h' h

/-- `c1` is the least parameter with a bounded orbit of 0. -/
theorem c1_isLeast (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    IsLeast {c | BddOrbit (g ep em c) 0} (c1 ep em) :=
  ⟨bdd_c1 ep em hep hem, fun _ hc => (bdd_zero_mem_Icc ep em _ hep hem hc).1⟩

/-- **Rate inequalities below `c_min`.** For `em ≤ 4 ep` and `s > s*`. -/
theorem rates_of_gt_sstar (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (h4 : em ≤ 4 * ep)
    (hs : sstar ep em < s) :
    1 < ep * s ∧ 1 < em * s ∧ 1 / ep + 1 / em < s ∧ 1 < (1 - ep * s) * (1 - em * s) := by
  obtain ⟨hq0, hqq⟩ := sqrt_facts ep em hep hem
  set q := Real.sqrt (ep * em) with hq
  have hq2 : q ≤ 2 * ep := by
    by_contra h
    push_neg at h
    have := mul_self_lt_mul_self (by linarith : (0 : ℝ) ≤ 2 * ep) h
    nlinarith
  have hpd : 1 / ep ≤ 2 / q := by
    rw [div_le_div_iff₀ hep hq0]; linarith
  have hspd : 1 / ep + 1 / em < s := by
    have : sstar ep em = 1 / em + 2 / q := by unfold sstar; rw [← hq]
    linarith
  have hiep : 0 < 1 / ep := one_div_pos.mpr hep
  have hiem : 0 < 1 / em := one_div_pos.mpr hem
  have hspos : 0 < s := by linarith
  have h1 : 1 < ep * s := by
    have : ep * (1 / ep) = 1 := by field_simp
    nlinarith [mul_lt_mul_of_pos_left (by linarith : 1 / ep < s) hep]
  have h2 : 1 < em * s := by
    have : em * (1 / em) = 1 := by field_simp
    nlinarith [mul_lt_mul_of_pos_left (by linarith : 1 / em < s) hem]
  have hmul : em + ep < ep * em * s := by
    have e : ep * em * (1 / ep + 1 / em) = em + ep := by field_simp
    have := mul_lt_mul_of_pos_left hspd (mul_pos hep hem)
    linarith
  have h3 : 1 < (1 - ep * s) * (1 - em * s) := by
    have e : (1 - ep * s) * (1 - em * s) - 1 = s * (ep * em * s - (em + ep)) := by ring
    have : 0 < s * (ep * em * s - (em + ep)) := mul_pos hspos (by linarith)
    linarith
  exact ⟨h1, h2, hspd, h3⟩

end EtaFractal.OneD

module

public import EtaFractal.T4Interval

@[expose] public section

/-!
# Open Problem 1: the real bounded set of the orbit of 0 (preprint/op1/PROOF-OP1.md)

Map `g ep em c x = x + η(d) d`, `d = x² + c − x`, `η = ep` iff `d ≥ 0` (T4Interval).
Coordinates `c = (1 − s²)/4`, `s ≥ 0`, `x∓ = (1 ∓ s)/2`, `p' = x− − 1/ep`, `I = [p', x+]`.

* `not_bdd_of_gt_xp`, `not_bdd_of_lt_p` : starts right of `x+` or left of `p'` escape (PROOFS 3b).
* `bdd_of_mem_I` : starts in `I` stay bounded when `s ≤ s*`.
* `bdd_c1`, `c1_lt_cmin`, `op1_false` : **OP1 as stated is false for every `em ≠ 1`**: at
  `c1 = (1 − s1²)/4`, `s1 = (1 + √((1 − em)² + 4 em/ep))/em`, the orbit of 0 is `0, p', x+, x+, …`, and `c1 < c_min`.
* `vertex_bdd_iff_c` : for all rates, the orbit of the `em`-branch vertex `x_c = (em − 1)/(2 em)` is bounded iff
  `c ≤ 1/4`, `c_min ≤ c` and `1/em − 2/ep ≤ √(1 − 4c)`; `vertex_bdd_iff_Icc` : for `ep ≤ 2 em` this is `[c_min, 1/4]`.
* `op1_em_one` : for `em = 1` (then `x_c = 0`) and `ep ≤ 2`, the bounded set of the orbit of 0 is exactly `[c_min, 1/4]`.
* `zero_not_bdd_top`, `zero_bdd_of` : the orbit of 0 for any `em`: bounded for `max(0, 1 − 2/ep) ≤ s ≤ s*`, unbounded for
  `s < 1 − 2/ep` (only possible when `ep > 2`).
-/

namespace EtaFractal.OneD

/-- A bounded orbit of `x0` gives a bounded orbit of `f x0`. -/
lemma bdd_succ {f : ℝ → ℝ} {x0 : ℝ} (h : BddOrbit f x0) : BddOrbit f (f x0) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun n => ?_⟩
  have := hR (n + 1)
  rwa [Function.iterate_succ_apply] at this

/-- Right of `x+`: `g(x+ + δ) − x+ = δ (1 + ep (δ + s))`. -/
lemma step_right (ep em s δ : ℝ) (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    g ep em ((1 - s ^ 2) / 4) ((1 + s) / 2 + δ) - (1 + s) / 2 = δ * (1 + ep * (δ + s)) := by
  have e : ((1 + s) / 2 + δ) ^ 2 + (1 - s ^ 2) / 4 - ((1 + s) / 2 + δ) = δ * (δ + s) := by ring
  have hd : 0 ≤ ((1 + s) / 2 + δ) ^ 2 + (1 - s ^ 2) / 4 - ((1 + s) / 2 + δ) := by
    rw [e]; exact mul_nonneg hδ (by linarith)
  unfold g; rw [if_pos hd, e]; ring

/-- **3b (right).** Every orbit started to the right of `x+` is unbounded. -/
theorem not_bdd_of_gt_xp (ep em s x0 : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hx : (1 + s) / 2 < x0) :
    ¬ BddOrbit (g ep em ((1 - s ^ 2) / 4)) x0 := by
  obtain ⟨δ0, rfl⟩ : ∃ δ0, x0 = (1 + s) / 2 + δ0 := ⟨x0 - (1 + s) / 2, by ring⟩
  have hδ0 : 0 < δ0 := by linarith
  have ha : 0 < ep * δ0 := mul_pos hep hδ0
  have key : ∀ n : ℕ,
      δ0 * (1 + ep * δ0) ^ n ≤ (g ep em ((1 - s ^ 2) / 4))^[n] ((1 + s) / 2 + δ0) - (1 + s) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 1 ≤ (1 + ep * δ0) ^ n := one_le_pow₀ (by linarith)
      obtain ⟨δ, hδ⟩ : ∃ δ, (g ep em ((1 - s ^ 2) / 4))^[n] ((1 + s) / 2 + δ0) = (1 + s) / 2 + δ :=
        ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hδ] at ih
      have ih' : δ0 * (1 + ep * δ0) ^ n ≤ δ := by linarith
      have hδn : δ0 ≤ δ := by nlinarith [mul_le_mul_of_nonneg_left h1 hδ0.le]
      rw [Function.iterate_succ_apply', hδ, step_right ep em s δ hs (by linarith), pow_succ]
      have h2 : 1 + ep * δ0 ≤ 1 + ep * (δ + s) := by nlinarith
      calc δ0 * ((1 + ep * δ0) ^ n * (1 + ep * δ0))
          = (δ0 * (1 + ep * δ0) ^ n) * (1 + ep * δ0) := by ring
        _ ≤ δ * (1 + ep * δ0) := mul_le_mul_of_nonneg_right ih' (by linarith)
        _ ≤ δ * (1 + ep * (δ + s)) := mul_le_mul_of_nonneg_left h2 (by linarith)
  rintro ⟨R, hR⟩
  have hpos : 0 < ep * δ0 ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - ((1 + s) / 2 + δ0) + 1) / (ep * δ0 ^ 2))
  have hb : 1 + (n : ℝ) * (ep * δ0) ≤ (1 + ep * δ0) ^ n := one_add_mul_le_pow (by linarith) n
  have h1 := key n
  have h2 := hR n
  rw [Real.norm_eq_abs] at h2
  have h3 : R - ((1 + s) / 2 + δ0) + 1 < n * (ep * δ0 ^ 2) := by rwa [div_lt_iff₀ hpos] at hn
  have h4 : δ0 * (1 + n * (ep * δ0)) ≤ δ0 * (1 + ep * δ0) ^ n := mul_le_mul_of_nonneg_left hb hδ0.le
  have h5 := le_abs_self ((g ep em ((1 - s ^ 2) / 4))^[n] ((1 + s) / 2 + δ0))
  have e : δ0 * (1 + n * (ep * δ0)) = δ0 + n * (ep * δ0 ^ 2) := by ring
  linarith

/-- Left of `p'`: the next point lies right of `x+`. -/
lemma gt_xp_of_lt_p (ep em s x : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hx : x < (1 - s) / 2 - 1 / ep) :
    (1 + s) / 2 < g ep em ((1 - s ^ 2) / 4) x := by
  obtain ⟨v, rfl⟩ : ∃ v, x = (1 - s) / 2 + v := ⟨x - (1 - s) / 2, by ring⟩
  have hw : 0 < 1 / ep := one_div_pos.mpr hep
  have hv : v < -(1 / ep) := by linarith
  have hd : 0 ≤ ((1 - s) / 2 + v) ^ 2 + (1 - s ^ 2) / 4 - ((1 - s) / 2 + v) := by
    rw [d_eq']; exact (mul_pos_of_neg_of_neg (by linarith) (by linarith)).le
  unfold g; rw [if_pos hd, d_eq']
  have h1 : 1 + ep * v < 0 := by
    have := mul_lt_mul_of_pos_left hv hep
    rw [show ep * -(1 / ep) = -1 by field_simp] at this; linarith
  have h2 : v - s < 0 := by linarith
  have e : (1 - s) / 2 + v + ep * (v * (v - s)) - (1 + s) / 2 = (v - s) * (1 + ep * v) := by ring
  nlinarith [mul_pos_of_neg_of_neg h2 h1]

/-- **3b (left).** Every orbit started to the left of `p'` is unbounded. -/
theorem not_bdd_of_lt_p (ep em s x0 : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hx : x0 < (1 - s) / 2 - 1 / ep) :
    ¬ BddOrbit (g ep em ((1 - s ^ 2) / 4)) x0 := fun h =>
  not_bdd_of_gt_xp ep em s _ hep hs (gt_xp_of_lt_p ep em s x0 hep hs hx) (bdd_succ h)

/-- **3c/3d.** If `s ≤ s*`, every orbit started in `I` is bounded. -/
theorem bdd_of_mem_I (ep em s x0 : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s)
    (hss : s ≤ sstar ep em) (hx : x0 ∈ I ep s) : BddOrbit (g ep em ((1 - s ^ 2) / 4)) x0 := by
  have hinv := (inv_iff ep em s hep hem hs).2 hss
  have horb : ∀ n, (g ep em ((1 - s ^ 2) / 4))^[n] x0 ∈ I ep s := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  refine ⟨|(1 - s) / 2 - 1 / ep| + |(1 + s) / 2|, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := horb n
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le ((1 - s) / 2 - 1 / ep), abs_nonneg ((1 + s) / 2)]
  · linarith [le_abs_self ((1 + s) / 2), abs_nonneg ((1 - s) / 2 - 1 / ep)]

/-! ## The counterexample to OP1 as stated -/

noncomputable def s1 (ep em : ℝ) : ℝ := (1 + Real.sqrt ((1 - em) ^ 2 + 4 * em / ep)) / em
noncomputable def c1 (ep em : ℝ) : ℝ := (1 - s1 ep em ^ 2) / 4

lemma s1_facts (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    1 < s1 ep em ∧ em * s1 ep em ^ 2 - 2 * s1 ep em + (2 - em - 4 / ep) = 0 := by
  have hA : 0 < (1 - em) ^ 2 + 4 * em / ep := by positivity
  set r := Real.sqrt ((1 - em) ^ 2 + 4 * em / ep) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (1 - em) ^ 2 + 4 * em / ep := Real.sq_sqrt hA.le
  have h4 : 0 < 4 * em / ep := by positivity
  have hrm : em - 1 < r := by
    rcases le_or_gt em 1 with h | h
    · have : 0 < r := Real.sqrt_pos.2 hA
      linarith
    · nlinarith
  refine ⟨?_, ?_⟩
  · unfold s1; rw [← hr, lt_div_iff₀ hem]; linarith
  · unfold s1; rw [← hr]
    have e : em * ((1 + r) / em) ^ 2 - 2 * ((1 + r) / em) = (r ^ 2 - 1) / em := by
      field_simp; ring
    rw [e, hr2]; field_simp; ring

/-- At `c1` the orbit of 0 is `0, p', x+, x+, …`; in particular it is bounded (all rates). -/
theorem bdd_c1 (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) : BddOrbit (g ep em (c1 ep em)) 0 := by
  obtain ⟨h1, hid⟩ := s1_facts ep em hep hem
  have hw : 0 < 1 / ep := one_div_pos.mpr hep
  set S := s1 ep em with hS
  have hc : c1 ep em = (1 - S ^ 2) / 4 := rfl
  set p := (1 - S) / 2 - 1 / ep with hp
  set q := (1 + S) / 2 with hq
  have g0 : g ep em (c1 ep em) 0 = p := by
    have hd : ¬ (0 ≤ (0 : ℝ) ^ 2 + c1 ep em - 0) := by rw [hc]; push_neg; nlinarith
    unfold g; rw [if_neg hd, hc, hp]; linear_combination (-1 / 4 : ℝ) * hid
  have gp : g ep em (c1 ep em) p = q := by
    have e : p ^ 2 + (1 - S ^ 2) / 4 - p = (1 / ep) * (1 / ep + S) := by rw [hp]; ring
    have hd : 0 ≤ p ^ 2 + (1 - S ^ 2) / 4 - p := by
      rw [e]; exact mul_nonneg hw.le (by linarith)
    have hh : ep * (1 / ep * (1 / ep + S)) = 1 / ep + S := by
      rw [← mul_assoc, mul_one_div_cancel hep.ne', one_mul]
    unfold g; rw [hc, if_pos hd, e, hh, hp, hq]; ring
  have gq : g ep em (c1 ep em) q = q := by
    have e : q ^ 2 + (1 - S ^ 2) / 4 - q = 0 := by rw [hq]; ring
    unfold g; rw [hc, e]; simp
  have horb : ∀ n, (g ep em (c1 ep em))^[n] 0 = 0 ∨ (g ep em (c1 ep em))^[n] 0 = p ∨
      (g ep em (c1 ep em))^[n] 0 = q := by
    intro n
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h
      · right; left; rw [h, g0]
      · right; right; rw [h, gp]
      · right; right; rw [h, gq]
  refine ⟨|p| + |q|, fun n => ?_⟩
  rw [Real.norm_eq_abs]
  rcases horb n with h | h | h <;> rw [h]
  · rw [abs_zero]; positivity
  · linarith [abs_nonneg q]
  · linarith [abs_nonneg p]

/-- `s* < s1` iff `em ≠ 1`; here the direction used: `em ≠ 1 → c1 < c_min`. -/
theorem c1_lt_cmin (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) (h1 : em ≠ 1) :
    c1 ep em < cmin ep em := by
  obtain ⟨hq0, hqq⟩ := sqrt_facts ep em hep hem
  set q := Real.sqrt (ep * em) with hq
  have hA : 0 < (1 - em) ^ 2 + 4 * em / ep := by positivity
  set r := Real.sqrt ((1 - em) ^ 2 + 4 * em / ep) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (1 - em) ^ 2 + 4 * em / ep := Real.sq_sqrt hA.le
  have hne : (1 - em) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hsq : 0 < (1 - em) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
  have hrq2 : (r * q) ^ 2 = (1 - em) ^ 2 * ep * em + 4 * em ^ 2 := by
    rw [mul_pow, hr2, hqq]; field_simp
  have hrq : 2 * em < r * q := by
    by_contra h; push_neg at h
    have h0 : 0 ≤ r * q := mul_nonneg hr0 hq0.le
    have : (r * q) ^ 2 ≤ (2 * em) ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith [mul_pos (mul_pos hsq hep) hem]
  have hS : sstar ep em < s1 ep em := by
    unfold sstar s1; rw [← hq, ← hr]
    rw [div_add_div _ _ (ne_of_gt hem) (ne_of_gt hq0), div_lt_div_iff₀ (mul_pos hem hq0) hem]
    nlinarith [mul_lt_mul_of_pos_left hrq hem]
  have h0 : 0 ≤ sstar ep em := by unfold sstar; positivity
  rw [cmin_eq]; unfold c1
  nlinarith [mul_self_lt_mul_self h0 hS]

/-- **OP1 as stated is false for every `em ≠ 1`:** some `c < c_min` has a bounded orbit of 0. -/
theorem op1_counterexample (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) (h1 : em ≠ 1) :
    ∃ c, c < cmin ep em ∧ BddOrbit (g ep em c) 0 :=
  ⟨c1 ep em, c1_lt_cmin ep em hep hem h1, bdd_c1 ep em hep hem⟩

theorem op1_false (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) (h1 : em ≠ 1) :
    ¬ (∀ c, BddOrbit (g ep em c) 0 ↔ cmin ep em ≤ c ∧ c ≤ 1 / 4) := by
  intro H
  obtain ⟨c, hc, hb⟩ := op1_counterexample ep em hep hem h1
  exact absurd ((H c).1 hb).1 (not_le.mpr hc)

/-! ## The orbit of the `em`-branch vertex: exact for all rates -/

lemma vertex_eq (em s : ℝ) (hem : 0 < em) :
    (em - 1) / (2 * em) = (1 - s) / 2 + (em * s - 1) / (2 * em) := by
  field_simp; ring

theorem vertex_bdd_iff (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) :
    BddOrbit (g ep em ((1 - s ^ 2) / 4)) ((em - 1) / (2 * em)) ↔
      (1 / em - 2 / ep ≤ s ∧ s ≤ sstar ep em) := by
  obtain ⟨hq0, hqq⟩ := sqrt_facts ep em hep hem
  set q := Real.sqrt (ep * em) with hq
  have ha : em * (1 / em) = 1 := by field_simp
  have hb : ep * (1 / ep) = 1 := by field_simp
  have hb2 : 2 / ep = 2 * (1 / ep) := by ring
  have hw : 0 < 1 / ep := one_div_pos.mpr hep
  have h2em : 0 < 2 * em := by positivity
  rw [vertex_eq em s hem]
  set u := (em * s - 1) / (2 * em) with hu
  have hue : 2 * em * u = em * s - 1 := by rw [hu]; field_simp
  constructor
  · intro hB
    refine ⟨?_, ?_⟩
    · by_contra hlt; push_neg at hlt
      refine not_bdd_of_lt_p ep em s _ hep hs ?_ hB
      -- u < −1/ep
      have : em * s < em * (1 / em - 2 / ep) := mul_lt_mul_of_pos_left hlt hem
      rw [hb2] at this
      have hu' : u < -(1 / ep) := by
        by_contra h; push_neg at h
        nlinarith [mul_le_mul_of_nonneg_left h h2em.le]
      linarith
    · by_contra hlt; push_neg at hlt
      unfold sstar at hlt
      rw [← hq] at hlt
      set m := em * s - 1 with hm_def
      have hmq : 2 * em < m * q := by
        have h1 : em * q * (1 / em + 2 / q) = q + 2 * em := by field_simp
        have h2 := mul_lt_mul_of_pos_left hlt (mul_pos hem hq0)
        rw [h1] at h2
        nlinarith
      have hm0 : 0 < m := by
        by_contra hm; push_neg at hm; nlinarith [mul_nonpos_of_nonpos_of_nonneg hm hq0.le]
      have hepm : 4 * em < ep * m ^ 2 := by
        have h3 : (2 * em) ^ 2 < (m * q) ^ 2 := by
          have : 0 ≤ 2 * em := by positivity
          nlinarith
        have h4 : (m * q) ^ 2 = m ^ 2 * (ep * em) := by rw [mul_pow, hqq]
        rw [h4] at h3
        nlinarith
      have hu0 : 0 < u := by rw [hu]; exact div_pos hm0 h2em
      have hus : u < s := by
        by_contra h; push_neg at h
        nlinarith [mul_le_mul_of_nonneg_left h h2em.le, mul_nonneg hem.le hs]
      have hloc := local_right ep em s ((1 - s) / 2 + u) (by linarith) (by linarith)
      have e1 : (1 - s) / 2 + u - (1 - s) / 2 = u := by ring
      rw [e1] at hloc
      have key : u * ((1 - em * s) + em * u) = -(m * u) / 2 := by
        have : em * u * u = m * u / 2 := by nlinarith [hue]
        have : em * s * u = (m + 1) * u := by rw [hm_def]; ring
        nlinarith
      have hval : ep * (m * u) > 2 := by
        have : ep * (m * u) * (2 * em) = ep * m ^ 2 := by rw [← hue]; ring
        nlinarith
      have hlow : g ep em ((1 - s ^ 2) / 4) ((1 - s) / 2 + u) < (1 - s) / 2 - 1 / ep := by
        have : g ep em ((1 - s ^ 2) / 4) ((1 - s) / 2 + u) = (1 - s) / 2 - (m * u) / 2 := by
          linarith
        rw [this]
        have : 1 / ep < (m * u) / 2 := by
          rw [div_lt_div_iff₀ hep (by norm_num)]; nlinarith
        linarith
      exact not_bdd_of_lt_p ep em s _ hep hs hlow (bdd_succ hB)
  · rintro ⟨hlo, hhi⟩
    apply bdd_of_mem_I ep em s _ hep hem hs hhi
    constructor
    · have : em * (1 / em - 2 / ep) ≤ em * s := mul_le_mul_of_nonneg_left hlo hem.le
      rw [hb2] at this
      have hu' : -(1 / ep) ≤ u := by
        by_contra h; push_neg at h
        nlinarith [mul_lt_mul_of_pos_left h h2em]
      linarith
    · have : u ≤ s := by
        by_contra h; push_neg at h
        nlinarith [mul_lt_mul_of_pos_left h h2em, mul_nonneg hem.le hs]
      linarith

/-- `c_min ≤ c ↔ √(1 − 4c) ≤ s*` for `c ≤ 1/4`. -/
lemma cmin_le_iff (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) (hc : c ≤ 1 / 4) :
    cmin ep em ≤ c ↔ Real.sqrt (1 - 4 * c) ≤ sstar ep em := by
  have h0 : 0 ≤ sstar ep em := by
    unfold sstar; have := (sqrt_facts ep em hep hem).1; positivity
  have hs0 := Real.sqrt_nonneg (1 - 4 * c)
  have hs2 : Real.sqrt (1 - 4 * c) ^ 2 = 1 - 4 * c := Real.sq_sqrt (by linarith)
  rw [cmin_eq]
  constructor
  · intro h
    by_contra hlt; push_neg at hlt
    nlinarith [mul_self_lt_mul_self h0 hlt]
  · intro h
    nlinarith [mul_self_le_mul_self hs0 h]

/-- **Theorem C.** For all `ep, em > 0`: the orbit of `x_c = (em − 1)/(2 em)` is bounded iff
`c ≤ 1/4`, `c_min ≤ c` and `1/em − 2/ep ≤ √(1 − 4c)`. -/
theorem vertex_bdd_iff_c (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    BddOrbit (g ep em c) ((em - 1) / (2 * em)) ↔
      (c ≤ 1 / 4 ∧ cmin ep em ≤ c ∧ 1 / em - 2 / ep ≤ Real.sqrt (1 - 4 * c)) := by
  by_cases hc : c ≤ 1 / 4
  · set s := Real.sqrt (1 - 4 * c) with hs_def
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hcs : c = (1 - s ^ 2) / 4 := by rw [hs_def, Real.sq_sqrt (by linarith)]; ring
    have H := vertex_bdd_iff ep em s hep hem hs0
    rw [← hcs] at H
    rw [H, cmin_le_iff ep em c hep hem hc]
    tauto
  · push_neg at hc
    constructor
    · intro h; exact absurd h (not_bdd_of_gt ep em c _ hep hc)
    · rintro ⟨h, -⟩; exact absurd h (not_le.mpr hc)

/-- **Theorem C, interval form.** For `ep ≤ 2 em` the bounded set of the vertex orbit is exactly `[c_min, 1/4]`. -/
theorem vertex_bdd_iff_Icc (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) (h2 : ep ≤ 2 * em) :
    BddOrbit (g ep em c) ((em - 1) / (2 * em)) ↔ c ∈ Set.Icc (cmin ep em) (1 / 4) := by
  rw [vertex_bdd_iff_c ep em c hep hem, Set.mem_Icc]
  have hle : 1 / em - 2 / ep ≤ 0 := by
    have : 1 / em ≤ 2 / ep := by rw [div_le_div_iff₀ hem hep]; linarith
    linarith
  have := Real.sqrt_nonneg (1 - 4 * c)
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩

/-- **Theorem B (OP1 for `em = 1`).** For `em = 1` and `0 < ep ≤ 2` the bounded set of the orbit of 0 is
exactly `[c_min, 1/4]`; no condition `em ≤ 4 ep` is needed. -/
theorem op1_em_one (ep c : ℝ) (hep : 0 < ep) (hep2 : ep ≤ 2) :
    BddOrbit (g ep 1 c) 0 ↔ c ∈ Set.Icc (cmin ep 1) (1 / 4) := by
  have h := vertex_bdd_iff_Icc ep 1 c hep one_pos (by linarith)
  rwa [show ((1 : ℝ) - 1) / (2 * 1) = 0 by norm_num] at h

/-! ## The orbit of 0 for any `em`: what is decided -/

/-- Bounded for `1 − 2/ep ≤ s ≤ s*` (with `s ≥ 0`). -/
theorem zero_bdd_of (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s)
    (hlo : 1 - 2 / ep ≤ s) (hhi : s ≤ sstar ep em) : BddOrbit (g ep em ((1 - s ^ 2) / 4)) 0 := by
  apply bdd_of_mem_I ep em s 0 hep hem hs hhi
  have hb2 : 2 / ep = 2 * (1 / ep) := by ring
  constructor <;> linarith

/-- Unbounded for `s < 1 − 2/ep` (then `0 < p'`; possible only for `ep > 2`). -/
theorem zero_not_bdd_top (ep em s : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hlt : s < 1 - 2 / ep) :
    ¬ BddOrbit (g ep em ((1 - s ^ 2) / 4)) 0 := by
  apply not_bdd_of_lt_p ep em s 0 hep hs
  have hb2 : 2 / ep = 2 * (1 / ep) := by ring
  linarith

/-- **Sharp answer to OP1 as phrased.** The bounded set of the orbit of 0 is exactly `[c_min, 1/4]`
iff `em = 1` and `ep ≤ 2`. -/
theorem op1_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    (∀ c, BddOrbit (g ep em c) 0 ↔ c ∈ Set.Icc (cmin ep em) (1 / 4)) ↔ (em = 1 ∧ ep ≤ 2) := by
  constructor
  · intro H
    have h1 : em = 1 := by
      by_contra hne
      exact op1_false ep em hep hem hne (fun c => by rw [H c, Set.mem_Icc])
    refine ⟨h1, ?_⟩
    by_contra h2; push_neg at h2
    have hb : (0 : ℝ) < 1 - 2 / ep := by
      have : 2 / ep < 1 := by rw [div_lt_one hep]; exact h2
      linarith
    have hn := zero_not_bdd_top ep em 0 hep le_rfl hb
    have hq : ((1 : ℝ) - 0 ^ 2) / 4 = 1 / 4 := by norm_num
    rw [hq] at hn
    apply hn
    rw [H, Set.mem_Icc]
    refine ⟨?_, le_rfl⟩
    rw [cmin_eq]; nlinarith [sq_nonneg (sstar ep em)]
  · rintro ⟨rfl, h2⟩ c
    exact op1_em_one ep c hep h2

end EtaFractal.OneD

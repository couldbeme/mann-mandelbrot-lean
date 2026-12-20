module

public import EtaFractal.OP1

@[expose] public section

/-!
# Open Problem 2: the band below c_min (preprint/op/OP2/PROOF-OP2.md)

Map `g ep em c x = x + η(d) d`, `d = x² + c − x`, `η = ep` iff `d ≥ 0` (T4Interval).
Coordinates `c = (1 − s²)/4`, `x∓ = (1 ∓ s)/2`.

* `capture_step`, `monotone_capture` : if `0 ≤ s ≤ 1` and `ep (1 + s) ≤ 2`, the orbit of 0 stays in
  `[0, x−]` (it increases to `x−` without ever using the `em` branch), so it is bounded.
* `bdd_zero_of_nonneg` : for `ep ≤ 1` the orbit of 0 is bounded for every `c ∈ [0, 1/4]`, whatever `em`.
* `cmin_pos_iff`, `band_contains_Ico` : if moreover `c_min > 0` (iff `s* < 1`), every `c ∈ [0, c_min)` lies in
  the band of bounded `c` below `c_min`.
* `s1_gt_spd_iff`, `c1_lt_cpd_iff` : OP1's parameter `c1` (orbit `0, p', x+, x+, …`) lies below `c_pd`
  iff `r (r − 4) < (1 − em)²`, `r = em/ep`.
* `bdd_below_cpd_example` : at `(ep, em) = (1, 8)` (so `em > 4 ep`) there is a `c < c_pd` with a bounded
  orbit of 0; the band is not contained in `[c_pd, c_min]`.
* `g_reflect` : on `(x−, x+)` the map is symmetric about the `em`-branch vertex `x_c = (em − 1)/(2 em)`.
-/

namespace EtaFractal.OneD

/-- One step of the monotone capture: `[0, x−]` is mapped into `[x, x−]`. -/
lemma capture_step (ep em s x : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (h2 : ep * (1 + s) ≤ 2)
    (hx0 : 0 ≤ x) (hx1 : x ≤ (1 - s) / 2) :
    x ≤ g ep em ((1 - s ^ 2) / 4) x ∧ g ep em ((1 - s ^ 2) / 4) x ≤ (1 - s) / 2 := by
  have hl := local_left ep em s x hs hx1
  set f := (1 - ep * s) + ep * (x - (1 - s) / 2) with hf
  have hf0 : 0 ≤ f := by
    have : ep * (0 - (1 - s) / 2) ≤ ep * (x - (1 - s) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hep.le
    nlinarith
  have hf1 : f ≤ 1 := by
    have : ep * (x - (1 - s) / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hep.le (by linarith)
    nlinarith [mul_nonneg hep.le hs]
  have hneg : x - (1 - s) / 2 ≤ 0 := by linarith
  constructor
  · -- g x − x− = (x − x−) f ≥ x − x−  since f ≤ 1 and x − x− ≤ 0
    nlinarith [mul_le_mul_of_nonpos_left hf1 hneg]
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hf0]

/-- **Monotone capture.** If `0 ≤ s ≤ 1` and `ep (1 + s) ≤ 2`, every iterate of 0 lies in `[0, x−]`. -/
theorem monotone_capture (ep em s : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h2 : ep * (1 + s) ≤ 2) (n : ℕ) :
    0 ≤ (g ep em ((1 - s ^ 2) / 4))^[n] 0 ∧ (g ep em ((1 - s ^ 2) / 4))^[n] 0 ≤ (1 - s) / 2 := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := capture_step ep em s _ hep hs h2 ih.1 ih.2
    exact ⟨le_trans ih.1 a, b⟩

theorem bdd_of_monotone_capture (ep em s : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (h2 : ep * (1 + s) ≤ 2) : BddOrbit (g ep em ((1 - s ^ 2) / 4)) 0 := by
  refine ⟨1, fun n => ?_⟩
  obtain ⟨a, b⟩ := monotone_capture ep em s hep hs hs1 h2 n
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

/-- For `ep ≤ 1` the orbit of 0 is bounded for every `c ∈ [0, 1/4]`, for every `em > 0`. -/
theorem bdd_zero_of_nonneg (ep em c : ℝ) (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 4) : BddOrbit (g ep em c) 0 := by
  set s := Real.sqrt (1 - 4 * c) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = 1 - 4 * c := Real.sq_sqrt (by linarith)
  have hcs : c = (1 - s ^ 2) / 4 := by linarith
  have hs1 : s ≤ 1 := by nlinarith
  rw [hcs]
  exact bdd_of_monotone_capture ep em s hep hs0 hs1 (by nlinarith)

/-- `c_min > 0` iff `s* < 1`. -/
theorem cmin_pos_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    0 < cmin ep em ↔ sstar ep em < 1 := by
  have hpos : 0 < sstar ep em := by
    unfold sstar
    have := Real.sqrt_pos.2 (mul_pos hep hem)
    positivity
  have e : cmin ep em = 1 / 4 - sstar ep em ^ 2 / 4 := by unfold cmin sstar; ring
  rw [e]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Band adjacent to c_min.** If `ep ≤ 1` and `c_min > 0`, every `c ∈ [0, c_min)` (all below `c_min`)
has a bounded orbit of 0. -/
theorem band_contains_Ico (ep em c : ℝ) (hep : 0 < ep) (hep1 : ep ≤ 1) (hem : 0 < em)
    (hc0 : 0 ≤ c) (hc : c < cmin ep em) : c < cmin ep em ∧ BddOrbit (g ep em c) 0 := by
  have hcm : cmin ep em ≤ 1 / 4 := by unfold cmin; nlinarith [sq_nonneg (1 / em + 2 / Real.sqrt (ep * em))]
  exact ⟨hc, bdd_zero_of_nonneg ep em c hep hep1 hc0 (by linarith)⟩

/-! ## OP1's `c1` below `c_pd` -/

theorem s1_gt_spd_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    1 / ep + 1 / em < s1 ep em ↔ (em / ep) * (em / ep - 4) < (1 - em) ^ 2 := by
  have hA : 0 ≤ (1 - em) ^ 2 + 4 * em / ep := by positivity
  set R := Real.sqrt ((1 - em) ^ 2 + 4 * em / ep) with hR
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = (1 - em) ^ 2 + 4 * em / ep := Real.sq_sqrt hA
  set r := em / ep with hr
  have hr0 : 0 < r := div_pos hem hep
  have h4 : 4 * em / ep = 4 * r := by rw [hr]; ring
  have key : 1 / ep + 1 / em < s1 ep em ↔ r < R := by
    unfold s1; rw [← hR]
    have e : 1 / ep + 1 / em = (r + 1) / em := by rw [hr]; field_simp
    rw [e, div_lt_div_iff_of_pos_right hem]; constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · intro h; nlinarith
  · intro h
    by_contra hc; push_neg at hc
    nlinarith [mul_le_mul hc hc hR0 hr0.le]

theorem c1_lt_cpd_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    c1 ep em < cpd ep em ↔ (em / ep) * (em / ep - 4) < (1 - em) ^ 2 := by
  rw [← s1_gt_spd_iff ep em hep hem]
  have h1 := (s1_facts ep em hep hem).1
  have hp : 0 < 1 / ep + 1 / em := by positivity
  unfold c1 cpd
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- At `(1, 8)` (`em > 4 ep`) there is a `c` below `c_pd` with a bounded orbit of 0. -/
theorem bdd_below_cpd_example :
    (4 : ℝ) * 1 < 8 ∧ ∃ c, c < cpd 1 8 ∧ c < cmin 1 8 ∧ BddOrbit (g 1 8 c) 0 := by
  refine ⟨by norm_num, c1 1 8, ?_, ?_, bdd_c1 1 8 one_pos (by norm_num)⟩
  · rw [c1_lt_cpd_iff 1 8 one_pos (by norm_num)]; norm_num
  · exact c1_lt_cmin 1 8 one_pos (by norm_num) (by norm_num)

/-- The `em` branch is symmetric about its vertex `x_c = (em − 1)/(2 em)`: if `x, y ∈ (x−, x+)` and
`x + y = 2 x_c`, then `g x = g y`. -/
theorem g_reflect (ep em s x y : ℝ) (hem : 0 < em)
    (hx1 : (1 - s) / 2 < x) (hx2 : x < (1 + s) / 2) (hy1 : (1 - s) / 2 < y) (hy2 : y < (1 + s) / 2)
    (hxy : x + y = (em - 1) / em) :
    g ep em ((1 - s ^ 2) / 4) x = g ep em ((1 - s ^ 2) / 4) y := by
  have a := local_right ep em s x hx1 hx2
  have b := local_right ep em s y hy1 hy2
  have hxy' : em * (x + y) = em - 1 := by rw [hxy]; field_simp
  have : g ep em ((1 - s ^ 2) / 4) x - g ep em ((1 - s ^ 2) / 4) y
      = (x - y) * (em * (x + y) + 1 - em) := by linear_combination a - b
  rw [hxy'] at this
  linarith [this, show (x - y) * (em - 1 + 1 - em) = 0 by ring]

end EtaFractal.OneD

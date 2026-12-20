module

public import EtaFractal.T4Interval

@[expose] public section

/-!
# T4 (continued). Stability of the fixed point x− and the threshold c_pd  (PROOFS.md §3e, lines 182–191)

PROOFS.md lines 183–191: "At x+ both one-sided slopes ... are > 1, so x+ always repels. Its [x−'s] one-sided slopes are
λ_L = 1 − η+s (left, η+) and λ_R = 1 − η−s (right, η−), both < 1. ... So x− is attracting iff it is not the case
that both slopes are negative with λ_Lλ_R > 1. ... x− loses stability at s_pd = 1/η+ + 1/η−,
c_pd = 1/4 − (1/η+ + 1/η−)²/4. The strict inequalities make the nonlinear O(ε²) terms irrelevant."

Formalized: for `0 < s < s_pd` the fixed point `x−` is attracting (every orbit started within some δ converges to it);
for `s > s_pd` it is repelling (every orbit started within δ, other than `x−` itself, leaves the δ-neighbourhood).
The proof uses a piecewise-linear Lyapunov function `V(v) = −v (v ≤ 0), β v (v > 0)` with the full nonlinear map.
`s > 0` is needed for "attracting": at `s = 0` (c = 1/4) `x− = x+` and points to the right escape.
-/

namespace EtaFractal.OneD

open Filter Topology

/-- `x ↦` a fixed point `p` attracts every orbit started within some `δ > 0`. -/
def Attracting (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ δ > 0, ∀ x, |x - p| < δ → Tendsto (fun n => f^[n] x) atTop (𝓝 p)

/-- Every orbit started within `δ` of `p`, other than `p`, leaves the `δ`-neighbourhood. -/
def Repelling (f : ℝ → ℝ) (p : ℝ) : Prop :=
  ∃ δ > 0, ∀ x, x ≠ p → |x - p| < δ → ∃ n, δ ≤ |f^[n] x - p|

/-- Weighted distance to `x−` in the coordinate `v = x − x−`. -/
noncomputable def V (β v : ℝ) : ℝ := if v ≤ 0 then -v else β * v

lemma V_zero (β : ℝ) : V β 0 = 0 := by simp [V]

lemma V_lower (β v : ℝ) (hβ : 0 < β) : min 1 β * |v| ≤ V β v := by
  unfold V; split_ifs with h
  · rw [abs_of_nonpos h]; nlinarith [min_le_left 1 β, neg_nonneg.mpr h]
  · push_neg at h; rw [abs_of_pos h]; nlinarith [min_le_right 1 β]

lemma V_upper (β v : ℝ) (hβ : 0 < β) : V β v ≤ max 1 β * |v| := by
  unfold V; split_ifs with h
  · rw [abs_of_nonpos h]; nlinarith [le_max_left 1 β, neg_nonneg.mpr h]
  · push_neg at h; rw [abs_of_pos h]; nlinarith [le_max_right 1 β]

/-- The map in the coordinate `v = x − x−`. -/
noncomputable def G (ep em s v : ℝ) : ℝ := g ep em ((1 - s ^ 2) / 4) ((1 - s) / 2 + v) - (1 - s) / 2

lemma G_left (ep em s v : ℝ) (hs : 0 ≤ s) (hv : v ≤ 0) : G ep em s v = v * ((1 - ep * s) + ep * v) := by
  unfold G; rw [local_left ep em s _ hs (by linarith)]; ring

lemma G_right (ep em s v : ℝ) (hv : 0 < v) (hvs : v < s) :
    G ep em s v = v * ((1 - em * s) + em * v) := by
  unfold G; rw [local_right ep em s _ (by linarith) (by linarith)]; ring

lemma iterate_G (ep em s x : ℝ) (n : ℕ) :
    (g ep em ((1 - s ^ 2) / 4))^[n + 1] x - (1 - s) / 2
      = G ep em s ((g ep em ((1 - s ^ 2) / 4))^[n] x - (1 - s) / 2) := by
  rw [Function.iterate_succ_apply']; unfold G; ring_nf

/-- One-step contraction of `V` under explicit margin conditions. -/
lemma step_contract (ep em s β ρ δ v : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) (hβ : 0 < β)
    (hδs : δ ≤ s) (hv : |v| < δ)
    (c1 : 1 - ep * s ≤ ρ) (c2 : β * (ep * δ - (1 - ep * s)) ≤ ρ)
    (c3 : (1 - em * s) + em * δ ≤ ρ) (c4 : -(1 - em * s) ≤ ρ * β) :
    V β (G ep em s v) ≤ ρ * V β v := by
  rcases le_or_gt v 0 with h0 | h0
  · rw [G_left ep em s v hs h0]
    have hVv : V β v = -v := by simp [V, h0]
    rw [hVv]
    have hav : -v < δ := by rw [abs_of_nonpos h0] at hv; exact hv
    set f := (1 - ep * s) + ep * v with hf
    have hfL : f ≤ 1 - ep * s := by nlinarith
    unfold V; split_ifs with h1
    · nlinarith [mul_le_mul_of_nonneg_left (hfL.trans c1) (neg_nonneg.mpr h0)]
    · have hf2 : -f ≤ ep * δ - (1 - ep * s) := by nlinarith
      have := mul_le_mul_of_nonneg_left hf2 (mul_nonneg hβ.le (neg_nonneg.mpr h0))
      nlinarith [mul_le_mul_of_nonneg_left c2 (neg_nonneg.mpr h0)]
  · have hvd : v < δ := by rw [abs_of_pos h0] at hv; exact hv
    rw [G_right ep em s v h0 (by linarith)]
    have hVv : V β v = β * v := by simp [V, not_le.mpr h0]
    rw [hVv]
    set f := (1 - em * s) + em * v with hf
    unfold V; split_ifs with h1
    · have hf0 : -f ≤ -(1 - em * s) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (hf0.trans c4) h0.le]
    · have hfR : f ≤ (1 - em * s) + em * δ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left (hfR.trans c3) (mul_nonneg hβ.le h0.le)]

/-- One-step expansion of `V` when both slopes are negative. -/
lemma step_expand (ep em s β ρ δ v : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) (hβ : 0 < β)
    (hδs : δ ≤ s) (hv : |v| < δ) (hv0 : v ≠ 0)
    (hρ : 0 ≤ ρ) (hL : 1 - ep * s < 0) (e1 : ρ ≤ β * (-(1 - ep * s)))
    (e2 : β * ρ ≤ -(1 - em * s) - em * δ) :
    ρ * V β v ≤ V β (G ep em s v) := by
  rcases lt_or_gt_of_ne hv0 with h0 | h0
  · rw [G_left ep em s v hs h0.le]
    have hVv : V β v = -v := by simp [V, h0.le]
    rw [hVv]
    set f := (1 - ep * s) + ep * v with hf
    have hf0 : f < 0 := by nlinarith
    have hpos : 0 < v * f := mul_pos_of_neg_of_neg h0 hf0
    have hVG : V β (v * f) = β * (v * f) := by simp [V, not_le.mpr hpos]
    rw [hVG]
    have hfL : -(1 - ep * s) ≤ -f := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left e1 (neg_nonneg.mpr h0.le),
      mul_le_mul_of_nonneg_left hfL (mul_nonneg hβ.le (neg_nonneg.mpr h0.le))]
  · have hvd : v < δ := by rw [abs_of_pos h0] at hv; exact hv
    rw [G_right ep em s v h0 (by linarith)]
    have hVv : V β v = β * v := by simp [V, not_le.mpr h0]
    rw [hVv]
    set f := (1 - em * s) + em * v with hf
    have hfR : -(1 - em * s) - em * δ ≤ -f := by nlinarith
    have hf0 : f < 0 := by
      have : em * v < em * δ := mul_lt_mul_of_pos_left hvd hem
      linarith [mul_nonneg hβ.le hρ]
    have hneg : v * f ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le hf0.le
    have hVG : V β (v * f) = -(v * f) := by simp [V, hneg]
    rw [hVG]
    nlinarith [mul_le_mul_of_nonneg_left (e2.trans hfR) h0.le]

/-- **3e, attracting side.** For `0 < s < s_pd = 1/η+ + 1/η−`, the fixed point `x− = (1 − s)/2` attracts. -/
theorem attracting_of_lt (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 < s)
    (hpd : s < 1 / ep + 1 / em) : Attracting (g ep em ((1 - s ^ 2) / 4)) ((1 - s) / 2) := by
  set lL := 1 - ep * s with hlL
  set lR := 1 - em * s with hlR
  have hlL1 : lL < 1 := by nlinarith
  have hlR1 : lR < 1 := by nlinarith
  -- product of slopes < 1 below s_pd
  have hprod : lL * lR < 1 := by
    have h1 : ep * em * s < ep + em := by
      have := mul_lt_mul_of_pos_left hpd (mul_pos hep hem)
      have e : ep * em * (1 / ep + 1 / em) = ep + em := by field_simp; ring
      linarith
    have e : lL * lR = 1 - s * (ep + em - ep * em * s) := by rw [hlL, hlR]; ring
    rw [e]; nlinarith
  -- choose the weight β
  obtain ⟨β, hβ0, hβR, hβL⟩ : ∃ β : ℝ, 0 < β ∧ -lR < β ∧ β * (-lL) < 1 := by
    by_cases hL : 0 ≤ lL
    · refine ⟨max (-lR) 0 + 1, by positivity, by linarith [le_max_left (-lR) 0], ?_⟩
      nlinarith [le_max_right (-lR) 0]
    · push_neg at hL
      have hLi : 0 < 1 / (-lL) := by have : 0 < -lL := by linarith
                                     positivity
      have hmax : max (-lR) 0 < 1 / (-lL) := by
        rcases le_or_gt 0 lR with hR | hR
        · rw [max_eq_right (by linarith)]; exact hLi
        · rw [max_eq_left (by linarith), lt_div_iff₀ (by linarith)]; nlinarith
      refine ⟨(max (-lR) 0 + 1 / (-lL)) / 2, by positivity, ?_, ?_⟩
      · linarith [le_max_left (-lR) 0]
      · have h1 : (max (-lR) 0 + 1 / (-lL)) / 2 < 1 / (-lL) := by linarith
        have := mul_lt_mul_of_pos_right h1 (show 0 < -lL by linarith)
        rwa [div_mul_cancel₀ _ (by linarith)] at this
  set ρ0 := max (max lL (-lR / β)) (max lR (-β * lL)) with hρ0
  have hρ0_1 : ρ0 < 1 := by
    have a1 : -lR / β < 1 := by rw [div_lt_one hβ0]; exact hβR
    have a2 : -β * lL < 1 := by linarith
    simp only [hρ0, max_lt_iff]; exact ⟨⟨hlL1, a1⟩, ⟨hlR1, a2⟩⟩
  have hρ0_0 : 0 ≤ ρ0 := by
    rcases le_or_gt 0 lR with hR | hR
    · exact le_trans hR (le_trans (le_max_left _ _) (le_max_right _ _))
    · have : 0 ≤ -lR / β := div_nonneg (by linarith) hβ0.le
      exact le_trans this (le_trans (le_max_right _ _) (le_max_left _ _))
  set ε := (1 - ρ0) / 2 with hε
  have hε0 : 0 < ε := by linarith
  set ρ := (1 + ρ0) / 2 with hρ
  set δ := min (s / 2) (min (ε / (em + 1)) (ε / (β * ep + 1))) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδs : δ ≤ s := le_trans (min_le_left _ _) (by linarith)
  have hemδ : em * δ ≤ ε := by
    have h1 : δ ≤ ε / (em + 1) := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : em * δ ≤ em * (ε / (em + 1)) := mul_le_mul_of_nonneg_left h1 hem.le
    have h3 : em * (ε / (em + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hβepδ : β * ep * δ ≤ ε := by
    have h1 : δ ≤ ε / (β * ep + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hbe : 0 < β * ep := mul_pos hβ0 hep
    have h2 : β * ep * δ ≤ β * ep * (ε / (β * ep + 1)) := mul_le_mul_of_nonneg_left h1 hbe.le
    have h3 : β * ep * (ε / (β * ep + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have c1 : lL ≤ ρ := by
    have : lL ≤ ρ0 := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have c2 : β * (ep * δ - lL) ≤ ρ := by
    have : -β * lL ≤ ρ0 := le_trans (le_max_right _ _) (le_max_right _ _)
    nlinarith
  have c3 : lR + em * δ ≤ ρ := by
    have : lR ≤ ρ0 := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have c4 : -lR ≤ ρ * β := by
    have h1 : -lR / β ≤ ρ0 := le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : -lR ≤ ρ0 * β := by rwa [div_le_iff₀ hβ0] at h1
    nlinarith
  have hρ1 : ρ < 1 := by linarith
  have hρ0' : 0 ≤ ρ := by linarith
  -- start radius
  set mm := min 1 β with hmm
  set MM := max 1 β with hMM
  have hmm0 : 0 < mm := lt_min one_pos hβ0
  have hMM0 : 0 < MM := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmM : mm ≤ MM := le_trans (min_le_left _ _) (le_max_left _ _)
  refine ⟨δ * mm / MM, by positivity, fun x hx => ?_⟩
  set v : ℕ → ℝ := fun n => (g ep em ((1 - s ^ 2) / 4))^[n] x - (1 - s) / 2 with hv
  have hv0 : |v 0| < δ * mm / MM := by simpa [hv] using hx
  have hV0 : V β (v 0) ≤ MM * |v 0| := V_upper β (v 0) hβ0
  have hrad : MM * |v 0| / mm < δ := by
    rw [div_lt_iff₀ hmm0]
    have := mul_lt_mul_of_pos_left hv0 hMM0
    have e : MM * (δ * mm / MM) = δ * mm := by field_simp
    linarith
  have key : ∀ n, |v n| < δ ∧ V β (v n) ≤ ρ ^ n * V β (v 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, by simp⟩
      have : δ * mm / MM ≤ δ := by
        rw [div_le_iff₀ hMM0]; nlinarith
      linarith
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hstep : V β (v (n + 1)) ≤ ρ * V β (v n) := by
        have e : v (n + 1) = G ep em s (v n) := iterate_G ep em s x n
        rw [e]
        exact step_contract ep em s β ρ δ (v n) hep hem hs.le hβ0 hδs ih1 c1 c2 c3 c4
      have hV2 : V β (v (n + 1)) ≤ ρ ^ (n + 1) * V β (v 0) := by
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left ih2 hρ0']
      refine ⟨?_, hV2⟩
      have hlow := V_lower β (v (n + 1)) hβ0
      have hpow : ρ ^ (n + 1) ≤ 1 := pow_le_one₀ hρ0' hρ1.le
      have hVnn : 0 ≤ V β (v 0) := le_trans (mul_nonneg hmm0.le (abs_nonneg _)) (V_lower β (v 0) hβ0)
      have h1 : mm * |v (n + 1)| ≤ MM * |v 0| := by nlinarith [mul_le_mul_of_nonneg_right hpow hVnn]
      have h2 : |v (n + 1)| ≤ MM * |v 0| / mm := by rw [le_div_iff₀ hmm0]; linarith
      linarith
  -- convergence
  have hbound : ∀ n, ‖v n‖ ≤ ρ ^ n * (V β (v 0) / mm) := by
    intro n
    rw [Real.norm_eq_abs]
    have := (key n).2
    have hlow := V_lower β (v n) hβ0
    rw [mul_div_assoc', le_div_iff₀ hmm0]
    linarith
  have hlim : Tendsto (fun n => ρ ^ n * (V β (v 0) / mm)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0' hρ1).mul_const (V β (v 0) / mm)
  have hv_lim : Tendsto v atTop (𝓝 0) := squeeze_zero_norm hbound hlim
  have := hv_lim.add_const ((1 - s) / 2)
  simpa [hv] using this

/-- **3e, repelling side.** For `s > s_pd`, the fixed point `x−` repels. -/
theorem repelling_of_gt (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em)
    (hpd : 1 / ep + 1 / em < s) : Repelling (g ep em ((1 - s ^ 2) / 4)) ((1 - s) / 2) := by
  have hs : 0 < s := lt_trans (by positivity) hpd
  obtain ⟨hL, hR, hprod⟩ := (slopes_flip_iff ep em s hep hem hs.le).2 hpd
  set lL := 1 - ep * s with hlL
  set lR := 1 - em * s with hlR
  have hLpos : 0 < -lL := by linarith
  have hgap : 1 / (-lL) < -lR := by
    rw [div_lt_iff₀ hLpos]; nlinarith
  set β := (1 / (-lL) + -lR) / 2 with hβ
  have hβ0 : 0 < β := by have : 0 < 1 / (-lL) := by positivity
                         linarith
  have hβL : 1 < β * (-lL) := by
    have h1 : 1 / (-lL) < β := by linarith
    have := mul_lt_mul_of_pos_right h1 hLpos
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have hβR : β < -lR := by linarith
  set ρ := min (β * (-lL)) (-lR / β) with hρ
  have hρ1 : 1 < ρ := by
    have : 1 < -lR / β := by rw [lt_div_iff₀ hβ0]; linarith
    exact lt_min hβL this
  set ρ' := (1 + ρ) / 2 with hρ'
  have hρ'1 : 1 < ρ' := by linarith
  have hgap2 : 0 < -lR - β * ρ' := by
    have h1 : ρ ≤ -lR / β := min_le_right _ _
    have h2 : β * ρ ≤ -lR := by rwa [le_div_iff₀ hβ0, mul_comm] at h1
    nlinarith
  set δ := min (s / 2) ((-lR - β * ρ') / (em + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδs : δ ≤ s := le_trans (min_le_left _ _) (by linarith)
  have e1 : ρ' ≤ β * (-lL) := by have : ρ ≤ β * (-lL) := min_le_left _ _
                                 linarith
  have e2 : β * ρ' ≤ -lR - em * δ := by
    have h1 : δ ≤ (-lR - β * ρ') / (em + 1) := min_le_right _ _
    have h2 : em * δ ≤ -lR - β * ρ' := by
      have := mul_le_mul_of_nonneg_left h1 hem.le
      have h3 : em * ((-lR - β * ρ') / (em + 1)) ≤ -lR - β * ρ' := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
      linarith
    linarith
  refine ⟨δ, hδ0, fun x hxne hx => ?_⟩
  by_contra hcon
  push_neg at hcon
  set v : ℕ → ℝ := fun n => (g ep em ((1 - s ^ 2) / 4))^[n] x - (1 - s) / 2 with hv
  have hv0ne : v 0 ≠ 0 := by simp [hv, sub_eq_zero, hxne]
  have hVpos : 0 < V β (v 0) := by
    have := V_lower β (v 0) hβ0
    have : 0 < min 1 β * |v 0| := mul_pos (lt_min one_pos hβ0) (abs_pos.mpr hv0ne)
    linarith
  have grow : ∀ n, ρ' ^ n * V β (v 0) ≤ V β (v n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hvn : |v n| < δ := hcon n
      have hVn : 0 < V β (v n) := lt_of_lt_of_le (mul_pos (pow_pos (by linarith) n) hVpos) ih
      have hvn0 : v n ≠ 0 := by intro h; rw [h, V_zero] at hVn; exact lt_irrefl _ hVn
      have e : v (n + 1) = G ep em s (v n) := iterate_G ep em s x n
      rw [e, pow_succ]
      have := step_expand ep em s β ρ' δ (v n) hep hem hs.le hβ0 hδs hvn hvn0 (by linarith) hL e1 e2
      nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ ρ' by linarith)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max 1 β * δ / V β (v 0)) hρ'1
  have h1 := grow n
  have h2 := V_upper β (v n) hβ0
  have h3 : max 1 β * |v n| ≤ max 1 β * δ :=
    mul_le_mul_of_nonneg_left (hcon n).le (le_trans zero_le_one (le_max_left _ _))
  rw [div_lt_iff₀ hVpos] at hn
  linarith

end EtaFractal.OneD

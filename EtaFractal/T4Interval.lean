module

public import EtaFractal.Common

@[expose] public section

/-!
# T4. The real 1D version: invariant interval, bounded set of the orbit of 0, and c_pd
(PROOFS.md §3, lines 132–194)

PROOFS.md line 150 (3c): "g(I) ⊆ I if and only if s ≤ s* := 1/η− + 2/√(η+η−)", I = [p', x+], p' = x− − 1/η+.
PROOFS.md lines 158–163 (3d): "For η+ ≤ 2, 0 ∈ I whenever c ≤ 1/4 ... the orbit of 0 is bounded for every
c ∈ [c_min, 1/4], c_min = (1 − s*²)/4 = 1/4 − (1/η− + 2/√(η+η−))²/4, and unbounded for c > 1/4."
PROOFS.md line 144 (3a): "c > 1/4 escapes".
PROOFS.md lines 184–189 (3e): one-sided slopes λ_L = 1 − η+s, λ_R = 1 − η−s; "Both slopes negative and
λ_Lλ_R = 1 gives η+η−s² = (η+ + η−)s, so x− loses stability at s_pd = 1/η+ + 1/η−,
c_pd = 1/4 − (1/η+ + 1/η−)²/4."
PROOFS.md lines 192–193: "c_pd < c_min iff 1/η+ > 2/√(η+η−) iff η− > 4η+".

Coordinates: s = √(1 − 4c) ≥ 0, so c = (1 − s²)/4, x∓ = (1 ∓ s)/2. The rule is η+ iff d ≥ 0 (θ = 0 on ℝ).
-/

namespace EtaFractal.OneD

/-- The real asymmetric map, rule `d ≥ 0 ↦ η+`. -/
noncomputable def g (ep em c x : ℝ) : ℝ :=
  x + (if 0 ≤ x ^ 2 + c - x then ep else em) * (x ^ 2 + c - x)

noncomputable def sstar (ep em : ℝ) : ℝ := 1 / em + 2 / Real.sqrt (ep * em)
noncomputable def cmin (ep em : ℝ) : ℝ := 1 / 4 - (1 / em + 2 / Real.sqrt (ep * em)) ^ 2 / 4
noncomputable def cpd (ep em : ℝ) : ℝ := 1 / 4 - (1 / ep + 1 / em) ^ 2 / 4

/-- The interval `I = [x− − 1/η+, x+]`. -/
def I (ep s : ℝ) : Set ℝ := Set.Icc ((1 - s) / 2 - 1 / ep) ((1 + s) / 2)

lemma d_eq (s x : ℝ) : x ^ 2 + (1 - s ^ 2) / 4 - x = (x - (1 - s) / 2) * (x - (1 - s) / 2 - s) := by
  ring

lemma sqrt_facts (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    0 < Real.sqrt (ep * em) ∧ Real.sqrt (ep * em) ^ 2 = ep * em :=
  ⟨Real.sqrt_pos.2 (mul_pos hep hem), Real.sq_sqrt (mul_pos hep hem).le⟩

lemma d_eq' (s v : ℝ) :
    ((1 - s) / 2 + v) ^ 2 + (1 - s ^ 2) / 4 - ((1 - s) / 2 + v) = v * (v - s) := by
  ring

/-- Upper bound on either branch: `v + η v(v − s) ≤ s` for `−1/η ≤ v ≤ s`. -/
lemma upper_branch (η s v : ℝ) (hη : 0 < η) (hv1 : -(1 / η) ≤ v) (hv2 : v ≤ s) :
    v + η * (v * (v - s)) ≤ s := by
  have h1 : 0 ≤ 1 + η * v := by
    have := mul_le_mul_of_nonneg_left hv1 hη.le
    rw [show η * -(1 / η) = -1 by field_simp] at this
    linarith
  have h2 : v + η * (v * (v - s)) - s = (v - s) * (1 + η * v) := by ring
  nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv2) h1]

/-- Lower bound on the η+ branch. -/
lemma lower_ep (ep s v : ℝ) (hep : 0 < ep) (hs : 0 ≤ s) (hv1 : -(1 / ep) ≤ v)
    (hd : 0 ≤ v * (v - s)) : -(1 / ep) ≤ v + ep * (v * (v - s)) := by
  rcases le_or_gt v 0 with hv | hv
  · have hw : ep * (1 / ep) = 1 := by field_simp
    have hsq : 0 ≤ (1 / ep) * (ep * v + 1 / 2) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
    have hexp : (1 / ep) * (ep * v + 1 / 2) ^ 2
        = ep * v ^ 2 * (ep * (1 / ep)) + v * (ep * (1 / ep)) + (1 / ep) / 4 := by ring
    rw [hw] at hexp
    have h3 : 0 ≤ -v * (ep * s) := mul_nonneg (neg_nonneg.mpr hv) (mul_nonneg hep.le hs)
    have h4 : 0 < 1 / ep := by positivity
    nlinarith
  · have : 0 ≤ ep * (v * (v - s)) := mul_nonneg hep.le hd
    have h4 : 0 < 1 / ep := by positivity
    linarith

/-- Lower bound on the η− branch, the step that needs `s ≤ s*`. -/
lemma lower_em (ep em s v q : ℝ) (hep : 0 < ep) (hem : 0 < em) (hq0 : 0 < q)
    (hqq : q ^ 2 = ep * em) (hss : s ≤ 1 / em + 2 / q) (hv0 : 0 < v) :
    -(1 / ep) ≤ v + em * (v * (v - s)) := by
  have h4 : 0 < 1 / ep := by positivity
  rcases le_or_gt (em * s) 1 with hm | hm
  · have : 0 ≤ v * (1 - em * s) + em * v ^ 2 :=
      add_nonneg (mul_nonneg hv0.le (by linarith)) (mul_nonneg hem.le (sq_nonneg v))
    have e : v + em * (v * (v - s)) = v * (1 - em * s) + em * v ^ 2 := by ring
    linarith
  · obtain ⟨m, hm_def⟩ : ∃ m, m = em * s - 1 := ⟨_, rfl⟩
    have hm0 : 0 < m := by linarith
    have hmq : m * q ≤ 2 * em := by
      have h1 : em * q * (1 / em + 2 / q) = q + 2 * em := by field_simp
      have h2 := mul_le_mul_of_nonneg_left hss (mul_pos hem hq0).le
      rw [h1] at h2
      have e : m * q = em * q * s - q := by rw [hm_def]; ring
      linarith
    have h3 : (m * q) ^ 2 ≤ (2 * em) ^ 2 := pow_le_pow_left₀ (by positivity) hmq 2
    have h5 : (ep * m ^ 2) * em ≤ (4 * em) * em := by
      have e1 : (m * q) ^ 2 = (ep * m ^ 2) * em := by rw [mul_pow, hqq]; ring
      have e2 : (2 * em) ^ 2 = (4 * em) * em := by ring
      rw [e1, e2] at h3; exact h3
    have hepm : ep * m ^ 2 ≤ 4 * em := le_of_mul_le_mul_right h5 hem
    have hid : 4 * em * ep * (v + em * (v * (v - s)) + 1 / ep)
        = ep * (2 * em * v - m) ^ 2 + (4 * em - ep * m ^ 2) := by
      rw [hm_def]; field_simp; ring
    have hnn : 0 ≤ 4 * em * ep * (v + em * (v * (v - s)) + 1 / ep) := by
      rw [hid]; nlinarith [mul_nonneg hep.le (sq_nonneg (2 * em * v - m))]
    have h4e : 0 < 4 * em * ep := by positivity
    have := (mul_nonneg_iff_of_pos_left h4e).1 hnn
    linarith

/-- **3c.** `g(I) ⊆ I ↔ s ≤ s*` (for all η± > 0, s ≥ 0). -/
theorem inv_iff (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) :
    (∀ x ∈ I ep s, g ep em ((1 - s ^ 2) / 4) x ∈ I ep s) ↔ s ≤ sstar ep em := by
  obtain ⟨hq0, hqq⟩ := sqrt_facts ep em hep hem
  set q := Real.sqrt (ep * em) with hq_def
  have hw : ep * (1 / ep) = 1 := by field_simp
  have hw0 : 0 < 1 / ep := by positivity
  set w := 1 / ep with hw_def
  unfold sstar
  constructor
  · -- necessity: if s > s*, the vertex of the η− branch is mapped below I
    intro H
    by_contra hlt
    push_neg at hlt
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
    set u := m / (2 * em) with hu_def
    have hu0 : 0 < u := by positivity
    have hu_em : 2 * em * u = m := by rw [hu_def]; field_simp
    have hus : u < s := by nlinarith
    have hx : (1 - s) / 2 + u ∈ I ep s := by
      constructor <;> linarith
    have hgx := (H _ hx).1
    have hdneg : ¬ (0 ≤ ((1 - s) / 2 + u) ^ 2 + (1 - s ^ 2) / 4 - ((1 - s) / 2 + u)) := by
      rw [d_eq]; push_neg
      have : (1 - s) / 2 + u - (1 - s) / 2 - s = u - s := by ring
      rw [this]; nlinarith
    unfold g at hgx
    rw [if_neg hdneg, d_eq] at hgx
    have e1 : (1 - s) / 2 + u - (1 - s) / 2 = u := by ring
    rw [e1] at hgx
    -- hgx : (1-s)/2 - w ≤ (1-s)/2 + u + em * (u * (u - s))
    have key : u + em * (u * (u - s)) = -(m * u) / 2 := by
      have : em * u * u = m * u / 2 := by nlinarith [hu_em]
      have : em * s * u = (m + 1) * u := by rw [hm_def]; ring
      nlinarith
    have hval : ep * (m * u) > 2 := by
      -- ep * m * u = ep m^2 / (2 em) > 2
      have : ep * (m * u) * (2 * em) = ep * m ^ 2 := by rw [← hu_em]; ring
      nlinarith
    nlinarith
  · -- sufficiency
    intro hss x hx
    obtain ⟨v, rfl⟩ : ∃ v, x = (1 - s) / 2 + v := ⟨x - (1 - s) / 2, by ring⟩
    obtain ⟨hx1, hx2⟩ := hx
    have hv1 : -w ≤ v := by linarith
    have hv2 : v ≤ s := by linarith
    unfold g
    rw [d_eq']
    split_ifs with hd
    · constructor
      · have := lower_ep ep s v hep hs hv1 hd
        linarith [hw_def]
      · have := upper_branch ep s v hep hv1 hv2
        linarith
    · push_neg at hd
      have hv0 : 0 < v := by
        by_contra h; push_neg at h
        exact absurd hd (not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos h (by linarith)))
      have hvs : v < s := by
        by_contra h; push_neg at h
        exact absurd hd (not_lt.mpr (mul_nonneg hv0.le (by linarith)))
      constructor
      · have := lower_em ep em s v q hep hem hq0 hqq hss hv0
        linarith [hw_def]
      · have := upper_branch em s v hem (by
          have : 0 < 1 / em := by positivity
          linarith) hvs.le
        linarith

/-- **3d.** For `0 < η+ ≤ 2`, `η− > 0`: the orbit of 0 is bounded for every `c ∈ [c_min, 1/4]`. -/
theorem bdd_orbit_zero (ep em c : ℝ) (hep : 0 < ep) (hep2 : ep ≤ 2) (hem : 0 < em)
    (hc1 : cmin ep em ≤ c) (hc2 : c ≤ 1 / 4) : BddOrbit (g ep em c) 0 := by
  set s := Real.sqrt (1 - 4 * c) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hcs : c = (1 - s ^ 2) / 4 := by
    rw [hs_def, Real.sq_sqrt (by linarith)]; ring
  have hstar0 : 0 ≤ sstar ep em := by
    unfold sstar; have := (sqrt_facts ep em hep hem).1; positivity
  have hss : s ≤ sstar ep em := by
    have h1 : 1 - 4 * c ≤ sstar ep em ^ 2 := by unfold cmin at hc1; unfold sstar; linarith
    calc s = Real.sqrt (1 - 4 * c) := rfl
      _ ≤ Real.sqrt (sstar ep em ^ 2) := Real.sqrt_le_sqrt h1
      _ = sstar ep em := Real.sqrt_sq hstar0
  have hinv := (inv_iff ep em s hep hem hs0).2 hss
  rw [← hcs] at hinv
  have h0 : (0 : ℝ) ∈ I ep s := by
    have : 1 / 2 ≤ 1 / ep := by rw [div_le_div_iff₀ (by norm_num) hep]; linarith
    constructor <;> linarith
  have horb : ∀ n, (g ep em c)^[n] 0 ∈ I ep s := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  refine ⟨|(1 - s) / 2 - 1 / ep| + |(1 + s) / 2|, fun n => ?_⟩
  obtain ⟨h1, h2⟩ := horb n
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_abs_le ((1 - s) / 2 - 1 / ep), abs_nonneg ((1 + s) / 2)]
  · linarith [le_abs_self ((1 + s) / 2), abs_nonneg ((1 - s) / 2 - 1 / ep)]

/-- **3a.** For `c > 1/4` every orbit is unbounded. -/
theorem not_bdd_of_gt (ep em c x0 : ℝ) (hep : 0 < ep) (hc : 1 / 4 < c) :
    ¬ BddOrbit (g ep em c) x0 := by
  have step : ∀ x, x + ep * (c - 1 / 4) ≤ g ep em c x := by
    intro x
    have hd : 0 ≤ x ^ 2 + c - x := by nlinarith [sq_nonneg (x - 1 / 2)]
    unfold g; rw [if_pos hd]; nlinarith [sq_nonneg (x - 1 / 2)]
  set δ := ep * (c - 1 / 4) with hδ
  have hδ0 : 0 < δ := mul_pos hep (by linarith)
  have hiter : ∀ n : ℕ, x0 + n * δ ≤ (g ep em c)^[n] x0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have := step ((g ep em c)^[n] x0)
      push_cast; linarith
  rintro ⟨R, hR⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - x0) / δ)
  have h1 := hiter n
  have h2 := hR n
  rw [Real.norm_eq_abs] at h2
  have h3 : R - x0 < n * δ := by rwa [div_lt_iff₀ hδ0] at hn
  linarith [le_abs_self ((g ep em c)^[n] x0)]

/-- Exact local form at `x−` from the left (η+ branch): slope `λ_L = 1 − η+ s`. -/
theorem local_left (ep em s x : ℝ) (hs : 0 ≤ s) (hx : x ≤ (1 - s) / 2) :
    g ep em ((1 - s ^ 2) / 4) x - (1 - s) / 2
      = (x - (1 - s) / 2) * ((1 - ep * s) + ep * (x - (1 - s) / 2)) := by
  have hd : 0 ≤ x ^ 2 + (1 - s ^ 2) / 4 - x := by
    rw [d_eq]; nlinarith
  unfold g; rw [if_pos hd, d_eq]; ring

/-- Exact local form at `x−` from the right (η− branch, on `(x−, x+)`): slope `λ_R = 1 − η− s`. -/
theorem local_right (ep em s x : ℝ) (hx1 : (1 - s) / 2 < x) (hx2 : x < (1 + s) / 2) :
    g ep em ((1 - s ^ 2) / 4) x - (1 - s) / 2
      = (x - (1 - s) / 2) * ((1 - em * s) + em * (x - (1 - s) / 2)) := by
  have hd : ¬ (0 ≤ x ^ 2 + (1 - s ^ 2) / 4 - x) := by
    rw [d_eq]; push_neg
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  unfold g; rw [if_neg hd, d_eq]; ring

/-- **3e (slope criterion).** Both one-sided slopes are negative with product `> 1` iff `s > s_pd`. -/
theorem slopes_flip_iff (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) :
    (1 - ep * s < 0 ∧ 1 - em * s < 0 ∧ 1 < (1 - ep * s) * (1 - em * s)) ↔ 1 / ep + 1 / em < s := by
  have hpd : 1 / ep + 1 / em = (ep + em) / (ep * em) := by field_simp; ring
  rw [hpd, div_lt_iff₀ (mul_pos hep hem)]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs0 : 0 < s := by
      by_contra h; push_neg at h; nlinarith
    nlinarith
  · intro h
    have hs0 : 0 < s := by
      by_contra h'; push_neg at h'; nlinarith [mul_pos hep hem]
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_pos hep hem, mul_pos hem hs0, mul_pos hep hs0]

/-- **3e (at the threshold).** At `s = s_pd` both slopes are negative and `λ_L λ_R = 1`. -/
theorem slopes_at_pd (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    let s := 1 / ep + 1 / em
    1 - ep * s < 0 ∧ 1 - em * s < 0 ∧ (1 - ep * s) * (1 - em * s) = 1 := by
  intro s
  have e1 : 1 - ep * s = -(ep / em) := by simp only [s]; field_simp; ring
  have e2 : 1 - em * s = -(em / ep) := by simp only [s]; field_simp; ring
  rw [e1, e2]
  refine ⟨by have : 0 < ep / em := by positivity
             linarith, by have : 0 < em / ep := by positivity
                          linarith, by field_simp⟩

/-- `c_pd` is the parameter at `s = s_pd`. -/
theorem cpd_eq (ep em : ℝ) : cpd ep em = (1 - (1 / ep + 1 / em) ^ 2) / 4 := by
  unfold cpd; ring

/-- `c_min` is the parameter at `s = s*`. -/
theorem cmin_eq (ep em : ℝ) : cmin ep em = (1 - sstar ep em ^ 2) / 4 := by
  unfold cmin sstar; ring

/-- **3e/3d comparison.** `c_pd < c_min ↔ η− > 4 η+`. -/
theorem cpd_lt_cmin_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    cpd ep em < cmin ep em ↔ 4 * ep < em := by
  obtain ⟨hq0, hqq⟩ := sqrt_facts ep em hep hem
  set q := Real.sqrt (ep * em)
  unfold cpd cmin
  have hA : 0 < 1 / em + 2 / q := by positivity
  have hB : 0 < 1 / ep + 1 / em := by positivity
  calc 1 / 4 - (1 / ep + 1 / em) ^ 2 / 4 < 1 / 4 - (1 / em + 2 / q) ^ 2 / 4
        ↔ (1 / em + 2 / q) ^ 2 < (1 / ep + 1 / em) ^ 2 := by constructor <;> intro h <;> linarith
    _ ↔ 1 / em + 2 / q < 1 / ep + 1 / em := sq_lt_sq₀ hA.le hB.le
    _ ↔ 2 / q < 1 / ep := by constructor <;> intro h <;> linarith
    _ ↔ 2 * ep < q := by rw [div_lt_div_iff₀ hq0 hep]; constructor <;> intro h <;> linarith
    _ ↔ (2 * ep) ^ 2 < q ^ 2 := (sq_lt_sq₀ (by positivity) hq0.le).symm
    _ ↔ 4 * ep < em := by
        rw [hqq]; constructor <;> intro h <;> nlinarith

end EtaFractal.OneD

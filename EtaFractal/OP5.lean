module

public import EtaFractal.T2Homogeneity
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

/-!
# OP5. Elementary bounds on the Hausdorff dimension of the boundary of `P`

* `one_le_dimH_frontier`: a bounded subset of `ℂ` with an interior point has frontier of Hausdorff
  dimension at least `1` (vertical lines through the interior meet the frontier; project to `re`).
* `dimH_le_two`: every subset of `ℂ` has Hausdorff dimension at most `2`.
* `Pset_bounded`: for every switching rule `K`, positive real rates and every start, `P` is bounded.
* `ball_subset_Pset`: if `|1 + η±(2a − 1)| ≤ q < 1` for both rates, a ball around `a − a²` lies in `P` for
  the start `a` (an invariant disc around the fixed point `a`).
* `dimH_frontier_zero_start`, `dimH_frontier_crit_start`: `1 ≤ dimH (∂P) ≤ 2` for the start `0` with
  rates in `(0, 2)`, and for the critical-type start `1/2 − 1/(2η−)` with `η− > η+/2`.
* `dimH_frontier_scale`: for direction-only rules, `dimH (∂P)` is unchanged by `(η+, η−) ↦ (kη+, kη−)`
  with the start `1/2 + w/k`; so for critical-type starts it depends on `r = η−/η+` only.
-/

namespace EtaFractal.OP5

open Complex Set Metric EtaFractal.Asym

/-! ### Two general facts about Hausdorff dimension in `ℂ` -/

theorem dimH_le_two (s : Set ℂ) : dimH s ≤ 2 := by
  have h := dimH_mono (subset_univ s)
  rw [Real.dimH_univ_eq_finrank ℂ, Complex.finrank_real_complex] at h
  exact_mod_cast h

theorem one_le_dimH_frontier {s : Set ℂ} (hb : Bornology.IsBounded s)
    (hi : (interior s).Nonempty) : 1 ≤ dimH (frontier s) := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior a ha
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have key : Ioo (a.re - ε) (a.re + ε) ⊆ re '' frontier s := by
    intro t ht
    let f : ℝ → ℂ := fun y => (t : ℂ) + (y : ℂ) * I
    have hf : Continuous f := by fun_prop
    have hfre : ∀ y, (f y).re = t := by intro y; simp [f]
    have hfim : ∀ y, (f y).im = y := by intro y; simp [f]
    have hA1 : (f ⁻¹' s).Nonempty := by
      refine ⟨a.im, ?_⟩
      show f a.im ∈ s
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, Complex.dist_eq_re_im, hfre, hfim, sub_self, zero_pow two_ne_zero,
        add_zero, Real.sqrt_sq_eq_abs, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    have hA2 : f ⁻¹' s ≠ univ := by
      intro h
      have hmem : (|R| + 1) ∈ f ⁻¹' s := by rw [h]; trivial
      have h1 := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 := Complex.abs_im_le_norm (f (|R| + 1))
      rw [hfim] at h2
      have h3 : R ≤ |R| := le_abs_self R
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |R| + 1)] at h2
      linarith
    obtain ⟨y, hy⟩ := (nonempty_frontier_iff (s := f ⁻¹' s)).2 ⟨hA1, hA2⟩
    exact ⟨f y, hf.frontier_preimage_subset s hy, hfre y⟩
  have hI : dimH (Ioo (a.re - ε) (a.re + ε)) = 1 := by
    rw [Real.dimH_of_nonempty_interior, Module.finrank_self, Nat.cast_one]
    rw [interior_Ioo]; exact nonempty_Ioo.2 (by linarith)
  have hlip : LipschitzWith ‖(reCLM : ℂ →L[ℝ] ℝ)‖₊ re := reCLM.lipschitzWith
  calc (1 : ENNReal) = dimH (Ioo (a.re - ε) (a.re + ε)) := hI.symm
    _ ≤ dimH (re '' frontier s) := dimH_mono key
    _ ≤ dimH (frontier s) := hlip.dimH_image_le _

/-! ### `P` is bounded -/

lemma step_eq (η c z : ℂ) : z + η * (z ^ 2 + c - z) = η * z ^ 2 + ((1 - η) * z + η * c) := by ring

/-- Lower bound used far from the start: `‖F z‖ ≥ m‖z‖² − b‖z‖ − M‖c‖`. -/
lemma norm_step_ge_z (η m M b : ℝ) (hm : 0 < m) (h1 : m ≤ η) (h2 : η ≤ M) (h3 : |1 - η| ≤ b)
    (c z : ℂ) : m * ‖z‖ ^ 2 - b * ‖z‖ - M * ‖c‖ ≤ ‖z + (η : ℂ) * (z ^ 2 + c - z)‖ := by
  rw [step_eq]
  have hη : 0 ≤ η := by linarith
  have e1 : ‖(η : ℂ) * z ^ 2‖ = η * ‖z‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
  have e2 : ‖(1 - (η : ℂ)) * z + (η : ℂ) * c‖ ≤ b * ‖z‖ + M * ‖c‖ := by
    calc ‖(1 - (η : ℂ)) * z + (η : ℂ) * c‖ ≤ ‖(1 - (η : ℂ)) * z‖ + ‖(η : ℂ) * c‖ := norm_add_le _ _
      _ = |1 - η| * ‖z‖ + η * ‖c‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη,
          show (1 - (η : ℂ)) = ((1 - η : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs]
      _ ≤ b * ‖z‖ + M * ‖c‖ := by
        gcongr
  have e3 : ‖(η : ℂ) * z ^ 2‖ ≤ ‖(η : ℂ) * z ^ 2 + ((1 - (η : ℂ)) * z + (η : ℂ) * c)‖
      + ‖(1 - (η : ℂ)) * z + (η : ℂ) * c‖ := by
    have := norm_sub_le ((η : ℂ) * z ^ 2 + ((1 - (η : ℂ)) * z + (η : ℂ) * c))
      ((1 - (η : ℂ)) * z + (η : ℂ) * c)
    simpa using this
  have e4 : m * ‖z‖ ^ 2 ≤ η * ‖z‖ ^ 2 := by gcongr
  linarith

/-- Lower bound used at the first step: `‖F z‖ ≥ m‖c‖ − M‖z‖² − b‖z‖`. -/
lemma norm_step_ge_c (η m M b : ℝ) (h1 : m ≤ η) (h2 : η ≤ M) (h3 : |1 - η| ≤ b) (hm : 0 < m)
    (c z : ℂ) : m * ‖c‖ - M * ‖z‖ ^ 2 - b * ‖z‖ ≤ ‖z + (η : ℂ) * (z ^ 2 + c - z)‖ := by
  have hη : 0 ≤ η := by linarith
  have e : z + (η : ℂ) * (z ^ 2 + c - z) = (η : ℂ) * c + ((η : ℂ) * z ^ 2 + (1 - (η : ℂ)) * z) := by
    ring
  rw [e]
  have e1 : ‖(η : ℂ) * c‖ = η * ‖c‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]
  have e2 : ‖(η : ℂ) * z ^ 2 + (1 - (η : ℂ)) * z‖ ≤ M * ‖z‖ ^ 2 + b * ‖z‖ := by
    calc ‖(η : ℂ) * z ^ 2 + (1 - (η : ℂ)) * z‖ ≤ ‖(η : ℂ) * z ^ 2‖ + ‖(1 - (η : ℂ)) * z‖ :=
          norm_add_le _ _
      _ = η * ‖z‖ ^ 2 + |1 - η| * ‖z‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη,
          show (1 - (η : ℂ)) = ((1 - η : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs]
      _ ≤ M * ‖z‖ ^ 2 + b * ‖z‖ := by gcongr
  have e3 := norm_sub_le ((η : ℂ) * c + ((η : ℂ) * z ^ 2 + (1 - (η : ℂ)) * z))
      ((η : ℂ) * z ^ 2 + (1 - (η : ℂ)) * z)
  simp only [add_sub_cancel_right] at e3
  have e4 : m * ‖c‖ ≤ η * ‖c‖ := by gcongr
  linarith

section Bounded

variable (K : ℂ → Prop) (ep em : ℝ)

/-- Shorthand for the map with real rates. -/
noncomputable abbrev G (c : ℂ) : ℂ → ℂ := Fa K (ep : ℂ) (em : ℂ) c

lemma G_lower_z (hep : 0 < ep) (hem : 0 < em) (c z : ℂ) :
    min ep em * ‖z‖ ^ 2 - max |1 - ep| |1 - em| * ‖z‖ - max ep em * ‖c‖ ≤ ‖G K ep em c z‖ := by
  have hm : 0 < min ep em := lt_min hep hem
  unfold G Fa
  split_ifs
  · exact norm_step_ge_z ep _ _ _ hm (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) c z
  · exact norm_step_ge_z em _ _ _ hm (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) c z

lemma G_lower_c (hep : 0 < ep) (hem : 0 < em) (c z : ℂ) :
    min ep em * ‖c‖ - max ep em * ‖z‖ ^ 2 - max |1 - ep| |1 - em| * ‖z‖ ≤ ‖G K ep em c z‖ := by
  have hm : 0 < min ep em := lt_min hep hem
  unfold G Fa
  split_ifs
  · exact norm_step_ge_c ep _ _ _ (min_le_left _ _) (le_max_left _ _) (le_max_left _ _) hm c z
  · exact norm_step_ge_c em _ _ _ (min_le_right _ _) (le_max_right _ _) (le_max_right _ _) hm c z

/-- Escape region: there the norm at least doubles, and the region is forward invariant. -/
lemma G_escape_step (hep : 0 < ep) (hem : 0 < em) (c z : ℂ)
    (h1 : 2 * (max |1 - ep| |1 - em| + 2) ≤ min ep em * ‖z‖)
    (h2 : 2 * max ep em * ‖c‖ ≤ min ep em * ‖z‖ ^ 2) : 2 * ‖z‖ ≤ ‖G K ep em c z‖ := by
  have hl := G_lower_z K ep em hep hem c z
  set m := min ep em
  set M := max ep em
  set b := max |1 - ep| |1 - em|
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have h3 : 2 * (b + 2) * ‖z‖ ≤ m * ‖z‖ ^ 2 := by nlinarith
  nlinarith

lemma G_escape_iter (hep : 0 < ep) (hem : 0 < em) (c z : ℂ)
    (h1 : 2 * (max |1 - ep| |1 - em| + 2) ≤ min ep em * ‖z‖)
    (h2 : 2 * max ep em * ‖c‖ ≤ min ep em * ‖z‖ ^ 2) (n : ℕ) :
    2 ^ n * ‖z‖ ≤ ‖(G K ep em c)^[n] z‖ := by
  have hm : 0 < min ep em := lt_min hep hem
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hs := G_escape_step K ep em hep hem c z h1 h2
    have hz : ‖z‖ ≤ ‖G K ep em c z‖ := by linarith [norm_nonneg z]
    have h1' : 2 * (max |1 - ep| |1 - em| + 2) ≤ min ep em * ‖G K ep em c z‖ :=
      h1.trans (by gcongr)
    have h2' : 2 * max ep em * ‖c‖ ≤ min ep em * ‖G K ep em c z‖ ^ 2 :=
      h2.trans (by gcongr)
    have := ih (G K ep em c z) h1' h2'
    rw [Function.iterate_succ_apply]
    calc 2 ^ (n + 1) * ‖z‖ = 2 ^ n * (2 * ‖z‖) := by ring
      _ ≤ 2 ^ n * ‖G K ep em c z‖ := by gcongr
      _ ≤ _ := this

/-- A sharper escape region, used by the computer-assisted part: if `λ > 1`, `b + λ ≤ 2m‖z‖` and
`M‖c‖ ≤ m‖z‖² − (b + λ)‖z‖`, then `‖F^n z‖ ≥ λ^n ‖z‖` (the region is forward invariant). -/
lemma G_escape_iter_lam (hep : 0 < ep) (hem : 0 < em) (lam : ℝ) (hlam : 1 < lam) (c z : ℂ)
    (h1 : max |1 - ep| |1 - em| + lam ≤ 2 * min ep em * ‖z‖)
    (h2 : max ep em * ‖c‖ ≤ min ep em * ‖z‖ ^ 2 - (max |1 - ep| |1 - em| + lam) * ‖z‖) (n : ℕ) :
    lam ^ n * ‖z‖ ≤ ‖(G K ep em c)^[n] z‖ := by
  have hm : 0 < min ep em := lt_min hep hem
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    have hl := G_lower_z K ep em hep hem c z
    set m := min ep em
    set M := max ep em
    set b := max |1 - ep| |1 - em|
    have hz : 0 ≤ ‖z‖ := norm_nonneg z
    have hs : lam * ‖z‖ ≤ ‖G K ep em c z‖ := by nlinarith
    have hzz : ‖z‖ ≤ ‖G K ep em c z‖ := by nlinarith
    have h1' : b + lam ≤ 2 * m * ‖G K ep em c z‖ := by nlinarith
    have h2' : M * ‖c‖ ≤ m * ‖G K ep em c z‖ ^ 2 - (b + lam) * ‖G K ep em c z‖ := by
      have hw := norm_nonneg (G K ep em c z)
      nlinarith [mul_le_mul_of_nonneg_left hzz hm.le]
    have := ih (G K ep em c z) h1' h2'
    rw [Function.iterate_succ_apply]
    calc lam ^ (n + 1) * ‖z‖ = lam ^ n * (lam * ‖z‖) := by ring
      _ ≤ lam ^ n * ‖G K ep em c z‖ := by gcongr
      _ ≤ _ := this

/-- In that region the orbit is unbounded (for `z ≠ 0`). -/
theorem not_bdd_of_escape_lam (hep : 0 < ep) (hem : 0 < em) (lam : ℝ) (hlam : 1 < lam) (c z : ℂ)
    (hz0 : z ≠ 0)
    (h1 : max |1 - ep| |1 - em| + lam ≤ 2 * min ep em * ‖z‖)
    (h2 : max ep em * ‖c‖ ≤ min ep em * ‖z‖ ^ 2 - (max |1 - ep| |1 - em| + lam) * ‖z‖) :
    ¬ BddOrbit (G K ep em c) z := by
  rintro ⟨R, hR⟩
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ‖z‖) hlam
  have h := G_escape_iter_lam K ep em hep hem lam hlam c z h1 h2 n
  have : R < lam ^ n * ‖z‖ := by rwa [div_lt_iff₀ hzpos] at hn
  linarith [hR n]

/-- **`P` is bounded**, for every rule `K`, positive real rates and every start `z0`. -/
theorem Pset_bounded (hep : 0 < ep) (hem : 0 < em) (z0 : ℂ) :
    Bornology.IsBounded (Pset K (ep : ℂ) (em : ℂ) z0) := by
  set m := min ep em with hmdef
  set M := max ep em with hMdef
  set b := max |1 - ep| |1 - em| with hbdef
  have hm : 0 < m := lt_min hep hem
  have hM : 0 < M := lt_max_of_lt_left hep
  have hb : 0 ≤ b := le_max_of_le_left (abs_nonneg _)
  set A := M * ‖z0‖ ^ 2 + b * ‖z0‖ with hA
  have hA0 : 0 ≤ A := by positivity
  set C := max (max (2 * A / m) (4 * (b + 2) / m ^ 2)) (8 * M / m ^ 3) with hC
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset ?_
  intro c hc
  by_contra hcC
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hcC
  have hc1 : 2 * A ≤ m * ‖c‖ := by
    have : 2 * A / m ≤ ‖c‖ := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hcC.le
    rw [div_le_iff₀ hm] at this; linarith
  have hc2 : 4 * (b + 2) ≤ m ^ 2 * ‖c‖ := by
    have : 4 * (b + 2) / m ^ 2 ≤ ‖c‖ := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hcC.le
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hc3 : 8 * M ≤ m ^ 3 * ‖c‖ := by
    have : 8 * M / m ^ 3 ≤ ‖c‖ := (le_max_right _ _).trans hcC.le
    rw [div_le_iff₀ (by positivity)] at this; linarith
  set z1 := G K ep em c z0 with hz1
  have hl : m * ‖c‖ - M * ‖z0‖ ^ 2 - b * ‖z0‖ ≤ ‖z1‖ := G_lower_c K ep em hep hem c z0
  have hx : m * ‖c‖ / 2 ≤ ‖z1‖ := by linarith
  have hcn : 0 ≤ ‖c‖ := norm_nonneg c
  have e1 : 2 * (b + 2) ≤ m * ‖z1‖ := by
    have : m * (m * ‖c‖ / 2) ≤ m * ‖z1‖ := by gcongr
    nlinarith
  have e2 : 2 * M * ‖c‖ ≤ m * ‖z1‖ ^ 2 := by
    have hx0 : 0 ≤ m * ‖c‖ / 2 := by positivity
    have : (m * ‖c‖ / 2) ^ 2 ≤ ‖z1‖ ^ 2 := by gcongr
    have : m * (m * ‖c‖ / 2) ^ 2 ≤ m * ‖z1‖ ^ 2 := by gcongr
    nlinarith
  have hesc := G_escape_iter K ep em hep hem c z1 e1 e2
  obtain ⟨R, hR⟩ := hc
  have hz1pos : 0 < ‖z1‖ := by
    have : 0 < m * ‖z1‖ := by linarith
    exact pos_of_mul_pos_right this hm.le
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R / ‖z1‖) (by norm_num : (1 : ℝ) < 2)
  have h := hR (n + 1)
  rw [Function.iterate_succ_apply] at h
  have := hesc n
  have : R < 2 ^ n * ‖z1‖ := by rwa [div_lt_iff₀ hz1pos] at hn
  unfold G at hesc
  linarith [hesc n]

end Bounded

/-! ### An open set of parameters inside `P` -/

/-- If `‖1 + η±(2a − 1)‖ ≤ q < 1` and `‖η±‖ ≤ M`, then the disc of radius `ρ = (1 − q)/(2M)` about `a` is
invariant for every `c` with `‖c − (a − a²)‖ < (1 − q)²/(4M²)`, whatever the rule; so these `c` lie in
`P(start a)`. -/
theorem ball_subset_Pset (K : ℂ → Prop) (ep em a : ℂ) (q M : ℝ) (hq : q < 1) (hM : 0 < M)
    (hep : ‖ep‖ ≤ M) (hem : ‖em‖ ≤ M) (h1 : ‖1 + ep * (2 * a - 1)‖ ≤ q)
    (h2 : ‖1 + em * (2 * a - 1)‖ ≤ q) :
    ball (a - a ^ 2) ((1 - q) ^ 2 / (4 * M ^ 2)) ⊆ Pset K ep em a := by
  intro c hc
  rw [Metric.mem_ball, dist_eq_norm] at hc
  set ρ := (1 - q) / (2 * M) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by positivity)
  have hMρ : M * ρ = (1 - q) / 2 := by rw [hρ]; field_simp
  have hδ : M * ((1 - q) ^ 2 / (4 * M ^ 2)) = ρ * ((1 - q) / 2) := by rw [hρ]; field_simp; ring
  -- one step keeps the closed disc
  have step : ∀ z, ‖z - a‖ ≤ ρ → ‖Fa K ep em c z - a‖ ≤ ρ := by
    intro z hz
    have key : ∀ η : ℂ, ‖η‖ ≤ M → ‖1 + η * (2 * a - 1)‖ ≤ q →
        ‖z + η * dd c z - a‖ ≤ ρ := by
      intro η hηM hηq
      have e : z + η * dd c z - a
          = (z - a) * ((1 + η * (2 * a - 1)) + η * (z - a)) + η * (c - (a - a ^ 2)) := by
        unfold dd; ring
      rw [e]
      have f1 : ‖(1 + η * (2 * a - 1)) + η * (z - a)‖ ≤ q + M * ρ := by
        calc _ ≤ ‖1 + η * (2 * a - 1)‖ + ‖η * (z - a)‖ := norm_add_le _ _
          _ ≤ q + M * ρ := by
            rw [norm_mul]; gcongr
      have f2 : ‖η * (c - (a - a ^ 2))‖ ≤ M * ((1 - q) ^ 2 / (4 * M ^ 2)) := by
        rw [norm_mul]; gcongr
      calc _ ≤ ‖(z - a) * ((1 + η * (2 * a - 1)) + η * (z - a))‖ + ‖η * (c - (a - a ^ 2))‖ :=
            norm_add_le _ _
        _ ≤ ρ * (q + M * ρ) + M * ((1 - q) ^ 2 / (4 * M ^ 2)) := by
            rw [norm_mul]; gcongr
        _ = ρ := by rw [hδ, hMρ]; ring
    unfold Fa
    split_ifs
    · exact key ep hep h1
    · exact key em hem h2
  have orb : ∀ n, ‖(Fa K ep em c)^[n] a - a‖ ≤ ρ := by
    intro n
    induction n with
    | zero => simp [hρ0]
    | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih
  refine ⟨‖a‖ + ρ, fun n => ?_⟩
  have := orb n
  calc ‖(Fa K ep em c)^[n] a‖ = ‖((Fa K ep em c)^[n] a - a) + a‖ := by ring_nf
    _ ≤ ‖(Fa K ep em c)^[n] a - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ ‖a‖ + ρ := by linarith

/-! ### `1 ≤ dimH ∂P ≤ 2` in two standard cases -/

/-- Start `0`, rates in `(0, 2)`, any rule. -/
theorem dimH_frontier_zero_start (K : ℂ → Prop) (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em)
    (hep2 : ep < 2) (hem2 : em < 2) :
    1 ≤ dimH (frontier (Pset K (ep : ℂ) (em : ℂ) 0)) ∧
      dimH (frontier (Pset K (ep : ℂ) (em : ℂ) 0)) ≤ 2 := by
  refine ⟨one_le_dimH_frontier (Pset_bounded K ep em hep hem 0) ?_, dimH_le_two _⟩
  set q := max |1 - ep| |1 - em|
  have hq : q < 1 := max_lt (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith)
  have hM : 0 < max ep em := lt_max_of_lt_left hep
  have hsub := ball_subset_Pset K (ep : ℂ) (em : ℂ) 0 q (max ep em) hq hM
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep]; exact le_max_left _ _)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hem]; exact le_max_right _ _)
    (by
      rw [show (1 : ℂ) + (ep : ℂ) * (2 * 0 - 1) = ((1 - ep : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]; exact le_max_left _ _)
    (by
      rw [show (1 : ℂ) + (em : ℂ) * (2 * 0 - 1) = ((1 - em : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]; exact le_max_right _ _)
  have hr : 0 < (1 - q) ^ 2 / (4 * max ep em ^ 2) := by
    have : 0 < 1 - q := by linarith
    positivity
  exact ⟨(0 : ℂ) - 0 ^ 2, interior_mono hsub (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr)⟩

/-- Critical-type start `1/2 − 1/(2η−)` with `η− > η+/2` (that is `r > 1/2`), any rule. -/
theorem dimH_frontier_crit_start (K : ℂ → Prop) (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em)
    (hr : ep < 2 * em) :
    1 ≤ dimH (frontier (Pset K (ep : ℂ) (em : ℂ) (1 / 2 - 1 / (2 * (em : ℂ))))) ∧
      dimH (frontier (Pset K (ep : ℂ) (em : ℂ) (1 / 2 - 1 / (2 * (em : ℂ))))) ≤ 2 := by
  refine ⟨one_le_dimH_frontier (Pset_bounded K ep em hep hem _) ?_, dimH_le_two _⟩
  have hem' : (em : ℂ) ≠ 0 := by exact_mod_cast hem.ne'
  set q := |1 - ep / em|
  have hq : q < 1 := by
    rw [abs_lt]
    have h1 : 0 < ep / em := div_pos hep hem
    have h2 : ep / em < 2 := by rw [div_lt_iff₀ hem]; linarith
    constructor <;> linarith
  have hq0 : 0 ≤ q := abs_nonneg _
  have hM : 0 < max ep em := lt_max_of_lt_left hep
  have e1 : (1 : ℂ) + (ep : ℂ) * (2 * (1 / 2 - 1 / (2 * (em : ℂ))) - 1) = ((1 - ep / em : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have e2 : (1 : ℂ) + (em : ℂ) * (2 * (1 / 2 - 1 / (2 * (em : ℂ))) - 1) = 0 := by
    field_simp; ring
  have hsub := ball_subset_Pset K (ep : ℂ) (em : ℂ) (1 / 2 - 1 / (2 * (em : ℂ))) q (max ep em) hq hM
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep]; exact le_max_left _ _)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hem]; exact le_max_right _ _)
    (by rw [e1, Complex.norm_real, Real.norm_eq_abs])
    (by rw [e2, norm_zero]; exact hq0)
  have hr' : 0 < (1 - q) ^ 2 / (4 * max ep em ^ 2) := by
    have : 0 < 1 - q := by linarith
    positivity
  exact ⟨_, interior_mono hsub (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr')⟩

/-! ### The dimension depends on the rates only through their ratio -/

/-- `σ_k` as a homeomorphism of `ℂ`. -/
noncomputable def σHomeo (k : ℝ) (hk : k ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ (((k : ℂ) ^ 2)⁻¹) (by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      exact inv_ne_zero (pow_ne_zero 2 this))).trans
    (Homeomorph.addRight ((1 : ℂ) / 4 - ((k : ℂ) ^ 2)⁻¹ * (1 / 4)))

lemma σHomeo_apply (k : ℝ) (hk : k ≠ 0) (c : ℂ) : σHomeo k hk c = σ k c := by
  have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  simp only [σHomeo, Homeomorph.trans_apply, Homeomorph.coe_mulLeft₀, Homeomorph.coe_addRight, σ]
  field_simp; ring

theorem dimH_frontier_scale (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0)
    (ep em w : ℂ) :
    dimH (frontier (Pset K (k * ep) (k * em) (1 / 2 + w / k)))
      = dimH (frontier (Pset K ep em (1 / 2 + w))) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hσ : (σ k : ℂ → ℂ) = σHomeo k hk := funext fun c => (σHomeo_apply k hk c).symm
  rw [scale_eq K hK k hk, hσ, ← (σHomeo k hk).image_frontier]
  have hk2 : 0 < k ^ 2 := by positivity
  -- σ is a similarity with ratio 1/k²
  have hdist : ∀ x y : ℂ, dist (σHomeo k hk x) (σHomeo k hk y) = (k ^ 2)⁻¹ * dist x y := by
    intro x y
    rw [σHomeo_apply, σHomeo_apply, dist_eq_norm, dist_eq_norm]
    unfold σ
    rw [show (1 / 4 + (x - 1 / 4) / (k : ℂ) ^ 2) - (1 / 4 + (y - 1 / 4) / (k : ℂ) ^ 2)
        = (((k ^ 2)⁻¹ : ℝ) : ℂ) * (x - y) by push_cast; field_simp; ring]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk2)]
  have hlip : LipschitzWith (Real.toNNReal (k ^ 2)⁻¹) (σHomeo k hk) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [hdist, Real.coe_toNNReal _ (inv_pos.2 hk2).le]
  have hanti : AntilipschitzWith (Real.toNNReal (k ^ 2)) (σHomeo k hk) :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      rw [hdist, Real.coe_toNNReal _ hk2.le, ← mul_assoc, mul_inv_cancel₀ hk2.ne', one_mul]
  exact le_antisymm (hlip.dimH_image_le _) (hanti.le_dimH_image _)

end EtaFractal.OP5

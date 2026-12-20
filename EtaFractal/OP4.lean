module

public import EtaFractal.Common
public import EtaFractal.T1Symmetric
public import EtaFractal.T2Homogeneity

@[expose] public section

/-!
# OP4. Topology of the critical-start parameter set (PROOF-OP4.md)

Machine-checked parts of the OP4 answer. Units `η+ = 1`, `η− = r` (homogeneity, `Asym.P_eq_scaled_Q`), rule
`θ = 0` (`Asym.halfPlane 0`, ties go to `η+`), start `zt r = 1/2 − 1/(2r)`.

* `dd_zt`, `tie_step`, `left_step`: Lemma 1 (the first step jumps across the line `Re c = cc r`).
* `escape`: Lemma 2 (escape radius for the two-rate map).
* `mandelbrot_mem_iff`, `isCompact_mandelbrot`: `M` is compact (elementary proof).
* `not_homeomorph_of_not_isClosed`, `ne_affine_image_of_not_isClosed`: a set that is not closed is neither
  homeomorphic to `M` nor an affine image of `M` (Corollary A, given the certified non-closedness).
* `I_mem`, `neg_two_mem`, `one_not_mem`, `reflection_not_symmetry`: the elementary facts used in Lemma 5 and
  Theorem B (`i ∈ M`; `w ↦ −w − 1` does not preserve `M`).

The interval-arithmetic certificates (Theorems A and B) and the Douady–Hubbard step of Lemma 5 are not formalized.
-/

namespace EtaFractal.OP4

open Complex EtaFractal.Asym EtaFractal.Symmetric

/-- Abscissa of the tie line. -/
noncomputable def cc (r : ℝ) : ℝ := 1 / 4 - 1 / (4 * r ^ 2)

/-- Critical-type start in units `η+ = 1`. -/
noncomputable def zt (r : ℝ) : ℂ := 1 / 2 - 1 / (2 * (r : ℂ))

/-- The two-rate map with `θ = 0`, `η+ = 1`, `η− = r`. -/
noncomputable def G (r : ℝ) (c : ℂ) : ℂ → ℂ := Fa (halfPlane 0) 1 (r : ℂ) c

lemma halfPlane_zero (d : ℂ) : halfPlane 0 d ↔ 0 ≤ d.re := by
  unfold halfPlane; simp

theorem dd_zt (r : ℝ) (hr : r ≠ 0) (c : ℂ) : dd c (zt r) = c - (cc r : ℂ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  unfold dd zt cc; push_cast; field_simp; ring

/-- Lemma 1(i): on the line the first step is a tie and takes `η+ = 1`. -/
theorem tie_step (r : ℝ) (hr : r ≠ 0) (c : ℂ) (hc : c.re = cc r) :
    G r c (zt r) = zt r + I * (c.im : ℂ) := by
  have hd : dd c (zt r) = I * (c.im : ℂ) := by
    rw [dd_zt r hr]; apply Complex.ext <;> simp [hc]
  unfold G Fa
  rw [if_pos (by rw [halfPlane_zero, hd]; simp), hd, one_mul]

/-- Lemma 1(ii): left of the line the first step takes `η− = r` and lands on the critical value. -/
theorem left_step (r : ℝ) (hr : r ≠ 0) (c : ℂ) (hc : c.re < cc r) :
    G r c (zt r) = (r : ℂ) * c - (1 - (r : ℂ)) ^ 2 / (4 * (r : ℂ)) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hneg : ¬ halfPlane 0 (dd c (zt r)) := by
    rw [halfPlane_zero, dd_zt r hr]; simp; linarith
  unfold G Fa
  rw [if_neg hneg]
  unfold dd zt; field_simp; ring

/-- One step of the escape estimate. -/
lemma step_bound (r : ℝ) (hr : 0 < r) (c z : ℂ) :
    min 1 r * ‖z‖ ^ 2 - |1 - r| * ‖z‖ - max 1 r * ‖c‖ ≤ ‖G r c z‖ := by
  unfold G Fa
  have key : ∀ η : ℝ, 0 < η → η ≤ max 1 r → min 1 r ≤ η → |1 - η| ≤ |1 - r| →
      min 1 r * ‖z‖ ^ 2 - |1 - r| * ‖z‖ - max 1 r * ‖c‖ ≤ ‖z + (η : ℂ) * dd c z‖ := by
    intro η hη h1 h2 h3
    have hF : z + (η : ℂ) * dd c z = (η : ℂ) * z ^ 2 + ((1 - η : ℝ) : ℂ) * z + (η : ℂ) * c := by
      unfold dd; push_cast; ring
    rw [hF]
    have n1 : ‖(η : ℂ) * z ^ 2‖ = η * ‖z‖ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have n2 : ‖((1 - η : ℝ) : ℂ) * z‖ = |1 - η| * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have n3 : ‖(η : ℂ) * c‖ = η * ‖c‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
    have tri : ‖(η : ℂ) * z ^ 2‖ - ‖((1 - η : ℝ) : ℂ) * z‖ - ‖(η : ℂ) * c‖ ≤
        ‖(η : ℂ) * z ^ 2 + ((1 - η : ℝ) : ℂ) * z + (η : ℂ) * c‖ := by
      have := norm_sub_le ((η : ℂ) * z ^ 2 + ((1 - η : ℝ) : ℂ) * z + (η : ℂ) * c)
        (((1 - η : ℝ) : ℂ) * z + (η : ℂ) * c)
      have h2' := norm_add_le (((1 - η : ℝ) : ℂ) * z) ((η : ℂ) * c)
      have e : (η : ℂ) * z ^ 2 + ((1 - η : ℝ) : ℂ) * z + (η : ℂ) * c - (((1 - η : ℝ) : ℂ) * z + (η : ℂ) * c)
          = (η : ℂ) * z ^ 2 := by ring
      rw [e] at this
      linarith
    rw [n1, n2, n3] at tri
    have hz := norm_nonneg z
    have hc := norm_nonneg c
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖z‖), mul_le_mul_of_nonneg_right h3 hz,
      mul_le_mul_of_nonneg_right h1 hc]
  split_ifs with h
  · have := key 1 one_pos (le_max_left _ _) (min_le_left _ _) (by simp)
    simpa using this
  · exact key r hr (le_max_right _ _) (min_le_right _ _) le_rfl

/-- Lemma 2: escape radius for the two-rate map. -/
theorem escape (r : ℝ) (hr : 0 < r) (c z0 : ℂ) (R ρ : ℝ) (hc : ‖c‖ ≤ ρ)
    (hR1 : (|1 - r| + 2) / (2 * min 1 r) ≤ R)
    (hR2 : 0 ≤ min 1 r * R ^ 2 - (|1 - r| + 2) * R - max 1 r * ρ)
    (n0 : ℕ) (hn : R ≤ ‖(G r c)^[n0] z0‖) : ¬ BddOrbit (G r c) z0 := by
  have ha : 0 < min 1 r := lt_min one_pos hr
  have hRpos : 0 < R := by
    have : 0 < (|1 - r| + 2) / (2 * min 1 r) := by positivity
    linarith
  have hb : 0 ≤ max 1 r := le_trans zero_le_one (le_max_left _ _)
  -- doubling outside the radius
  have dbl : ∀ z : ℂ, R ≤ ‖z‖ → 2 * ‖z‖ ≤ ‖G r c z‖ := by
    intro z hz
    have h := step_bound r hr c z
    have hm : |1 - r| * ‖z‖ ≥ 0 := by positivity
    -- a t^2 - (m+2) t - b ρ ≥ 0 for t ≥ R
    have hq : 0 ≤ min 1 r * ‖z‖ ^ 2 - (|1 - r| + 2) * ‖z‖ - max 1 r * ρ := by
      have e : min 1 r * ‖z‖ ^ 2 - (|1 - r| + 2) * ‖z‖ - max 1 r * ρ
          - (min 1 r * R ^ 2 - (|1 - r| + 2) * R - max 1 r * ρ)
          = (‖z‖ - R) * (min 1 r * (‖z‖ + R) - (|1 - r| + 2)) := by ring
      have h1 : 0 ≤ ‖z‖ - R := by linarith
      have h2 : 0 ≤ min 1 r * (‖z‖ + R) - (|1 - r| + 2) := by
        have : (|1 - r| + 2) ≤ 2 * min 1 r * R := by
          rw [div_le_iff₀ (by positivity)] at hR1; linarith
        nlinarith
      nlinarith [mul_nonneg h1 h2]
    have hcb : max 1 r * ‖c‖ ≤ max 1 r * ρ := mul_le_mul_of_nonneg_left hc hb
    linarith
  have grow : ∀ k : ℕ, 2 ^ k * R ≤ ‖(G r c)^[n0 + k] z0‖ := by
    intro k
    induction k with
    | zero => simpa using hn
    | succ k ih =>
      have hk : R ≤ ‖(G r c)^[n0 + k] z0‖ := by
        have : R ≤ 2 ^ k * R := by
          have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          nlinarith
        linarith
      rw [show n0 + (k + 1) = (n0 + k) + 1 by ring, Function.iterate_succ_apply']
      have := dbl _ hk
      rw [pow_succ]; nlinarith
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / R) (by norm_num : (1 : ℝ) < 2)
  have h1 := grow k
  have h2 := hB (n0 + k)
  have : B < 2 ^ k * R := by rwa [div_lt_iff₀ hRpos] at hk
  linarith

/-! ## The Mandelbrot set is compact -/

lemma quad_iter_succ (C : ℂ) (n : ℕ) :
    (quad C)^[n + 1] 0 = ((quad C)^[n] 0) ^ 2 + C := by
  rw [Function.iterate_succ_apply']; rfl

/-- Escape for `w² + C` once `|w| > 2` and `|w| ≥ |C|`. -/
lemma quad_escape (C : ℂ) (n0 : ℕ) (h2 : 2 < ‖(quad C)^[n0] 0‖) (hC : ‖C‖ ≤ ‖(quad C)^[n0] 0‖) :
    ¬ BddOrbit (quad C) 0 := by
  set w0 := ‖(quad C)^[n0] 0‖ with hw0
  set δ := w0 - 2 with hδ
  have hδpos : 0 < δ := by linarith
  -- claim: ‖z_{n0+k}‖ ≥ (1 + δ)^k w0
  have grow : ∀ k : ℕ, (1 + δ) ^ k * w0 ≤ ‖(quad C)^[n0 + k] 0‖ := by
    intro k
    induction k with
    | zero => simp [hw0]
    | succ k ih =>
      set z := (quad C)^[n0 + k] 0
      have hz : w0 ≤ ‖z‖ := by
        have : (1 : ℝ) ≤ (1 + δ) ^ k := one_le_pow₀ (by linarith)
        nlinarith
      rw [show n0 + (k + 1) = (n0 + k) + 1 by ring, quad_iter_succ]
      have tri : ‖z‖ ^ 2 - ‖C‖ ≤ ‖z ^ 2 + C‖ := by
        have := norm_sub_le (z ^ 2 + C) C
        rw [show z ^ 2 + C - C = z ^ 2 by ring, norm_pow] at this
        linarith
      have : (1 + δ) * ‖z‖ ≤ ‖z‖ ^ 2 - ‖C‖ := by
        have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
        nlinarith
      rw [pow_succ]
      nlinarith
  rintro ⟨B, hB⟩
  have hw0pos : 0 < w0 := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (B / w0) (by linarith : (1 : ℝ) < 1 + δ)
  have h1 := grow k
  have h2 := hB (n0 + k)
  have : B < (1 + δ) ^ k * w0 := by rwa [div_lt_iff₀ hw0pos] at hk
  linarith

/-- `C ∈ M` iff every iterate of `0` has modulus at most `2`. -/
theorem mandelbrot_mem_iff (C : ℂ) : C ∈ Mandelbrot ↔ ∀ n : ℕ, ‖(quad C)^[n] 0‖ ≤ 2 := by
  constructor
  · intro hM n
    by_contra hn
    push_neg at hn
    unfold Mandelbrot at hM
    by_cases hC : ‖C‖ ≤ 2
    · exact quad_escape C n hn (by linarith) hM
    · push_neg at hC
      have h1 : (quad C)^[1] 0 = C := by simp [quad]
      exact quad_escape C 1 (by rw [h1]; exact hC) (by rw [h1]) hM
  · intro h
    exact ⟨2, h⟩

lemma continuous_quad_iter (n : ℕ) : Continuous fun C : ℂ => (quad C)^[n] 0 := by
  induction n with
  | zero => simp; exact continuous_const
  | succ n ih =>
    have : (fun C : ℂ => (quad C)^[n + 1] 0) = fun C => ((quad C)^[n] 0) ^ 2 + C := by
      funext C; exact quad_iter_succ C n
    rw [this]; exact (ih.pow 2).add continuous_id

theorem isCompact_mandelbrot : IsCompact Mandelbrot := by
  have hset : Mandelbrot = ⋂ n : ℕ, {C : ℂ | ‖(quad C)^[n] 0‖ ≤ 2} := by
    ext C; simp only [Set.mem_iInter, Set.mem_setOf_eq]; exact mandelbrot_mem_iff C
  have hclosed : IsClosed Mandelbrot := by
    rw [hset]
    exact isClosed_iInter fun n => isClosed_le ((continuous_quad_iter n).norm) continuous_const
  have hbdd : Bornology.IsBounded Mandelbrot := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨2, fun C hC => ?_⟩
    have := (mandelbrot_mem_iff C).mp hC 1
    simpa [quad] using this
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-! ## Non-closed sets are not homeomorphic to, nor affine images of, `M` -/

theorem not_homeomorph_of_not_isClosed {S K : Set ℂ} (hK : IsCompact K) (hS : ¬ IsClosed S) :
    IsEmpty (S ≃ₜ K) := by
  refine ⟨fun e => hS ?_⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  haveI : CompactSpace S := e.symm.compactSpace
  exact (isCompact_iff_compactSpace.mpr this).isClosed

theorem ne_affine_image_of_not_isClosed {S K : Set ℂ} (hK : IsCompact K) (hS : ¬ IsClosed S) (a b : ℂ) :
    S ≠ (fun w => a * w + b) '' K := by
  intro h
  apply hS
  rw [h]
  exact (hK.image (by fun_prop)).isClosed

/-- Corollary A in the form used by the paper. -/
theorem op4_of_not_isClosed {S : Set ℂ} (hS : ¬ IsClosed S) :
    IsEmpty (S ≃ₜ Mandelbrot) ∧ ∀ a b : ℂ, S ≠ (fun w => a * w + b) '' Mandelbrot :=
  ⟨not_homeomorph_of_not_isClosed isCompact_mandelbrot hS,
    ne_affine_image_of_not_isClosed isCompact_mandelbrot hS⟩

/-! ## Elementary members and non-members of `M` -/

theorem I_mem : I ∈ Mandelbrot := by
  rw [mandelbrot_mem_iff]
  have hs : ∀ n : ℕ, (quad I)^[n] 0 = 0 ∨ (quad I)^[n] 0 = I ∨ (quad I)^[n] 0 = -1 + I ∨
      (quad I)^[n] 0 = -I := by
    intro n
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [quad_iter_succ]
      rcases ih with h | h | h | h <;> rw [h]
      · right; left; ring
      · right; right; left; ring_nf; rw [I_sq]; ring
      · right; right; right; ring_nf; rw [I_sq]; ring
      · right; right; left; ring_nf; rw [I_sq]; ring
  intro n
  rcases hs n with h | h | h | h <;> rw [h]
  · simp
  · simp
  · have : ‖(-1 + I : ℂ)‖ ^ 2 = 2 := by
      rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg (-1 + I : ℂ)]
  · simp

theorem neg_two_mem : (-2 : ℂ) ∈ Mandelbrot := by
  rw [mandelbrot_mem_iff]
  have hs : ∀ n : ℕ, (quad (-2 : ℂ))^[n] (0 : ℂ) = 0 ∨ (quad (-2 : ℂ))^[n] (0 : ℂ) = -2 ∨ (quad (-2 : ℂ))^[n] (0 : ℂ) = 2 := by
    intro n
    induction n with
    | zero => left; rfl
    | succ n ih =>
      rw [quad_iter_succ]
      rcases ih with h | h | h <;> rw [h]
      · right; left; ring
      · right; right; ring
      · right; right; ring
  intro n
  rcases hs n with h | h | h <;> rw [h] <;> norm_num

theorem one_not_mem : (1 : ℂ) ∉ Mandelbrot := by
  rw [mandelbrot_mem_iff]
  intro h
  have h3 := h 3
  have : (quad (1 : ℂ))^[3] (0 : ℂ) = 5 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id, quad]; norm_num
  rw [this] at h3
  norm_num at h3

/-- The point reflection `w ↦ −w − 1` (the only non-trivial candidate left by the expansion of `Φ_M`)
does not preserve `M`. -/
theorem reflection_not_symmetry : (fun w : ℂ => -w - 1) '' Mandelbrot ≠ Mandelbrot := by
  intro h
  have : (1 : ℂ) ∈ (fun w : ℂ => -w - 1) '' Mandelbrot := ⟨-2, neg_two_mem, by ring⟩
  rw [h] at this
  exact one_not_mem this

/-! ## Disconnection by an escaping loop (Theorem C) -/

/-- A set that misses a circle and has points strictly inside and strictly outside it is not preconnected. -/
theorem not_isPreconnected_of_loop {S : Set ℂ} (c0 : ℂ) (ρ : ℝ)
    (hS : ∀ c ∈ S, dist c c0 ≠ ρ) (hin : ∃ c ∈ S, dist c c0 < ρ) (hout : ∃ c ∈ S, ρ < dist c c0) :
    ¬ IsPreconnected S := by
  intro hpc
  obtain ⟨a, haS, ha⟩ := hin
  obtain ⟨b, hbS, hb⟩ := hout
  have hU : IsOpen (Metric.ball c0 ρ) := Metric.isOpen_ball
  have hV : IsOpen {c : ℂ | ρ < dist c c0} := isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hcover : S ⊆ Metric.ball c0 ρ ∪ {c : ℂ | ρ < dist c c0} := by
    intro c hc
    rcases lt_or_gt_of_ne (hS c hc) with h | h
    · left; exact h
    · right; exact h
  obtain ⟨x, hxS, hx1, hx2⟩ := hpc _ _ hU hV hcover ⟨a, haS, ha⟩ ⟨b, hbS, hb⟩
  have h1 : dist x c0 < ρ := hx1
  have h2 : ρ < dist x c0 := hx2
  linarith

/-- If an open set `U` contains the circle and misses `S`, then the closure of `S` misses the circle. -/
theorem closure_misses_circle {S U : Set ℂ} (c0 : ℂ) (ρ : ℝ) (hU : IsOpen U)
    (hcirc : ∀ c : ℂ, dist c c0 = ρ → c ∈ U) (hSU : Disjoint S U) :
    ∀ c ∈ closure S, dist c c0 ≠ ρ := by
  intro c hc hd
  obtain ⟨x, hxU, hxS⟩ := mem_closure_iff.1 hc U hU (hcirc c hd)
  exact Set.disjoint_left.1 hSU hxS hxU

/-- A non-preconnected set is not homeomorphic to a preconnected one. -/
theorem not_homeomorph_of_not_isPreconnected {S K : Set ℂ} (hK : IsPreconnected K)
    (hS : ¬ IsPreconnected S) : IsEmpty (S ≃ₜ K) := by
  refine ⟨fun e => hS ?_⟩
  haveI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hu : IsPreconnected (Set.univ : Set S) := by
    have := (isPreconnected_univ (α := K)).image e.symm e.symm.continuous.continuousOn
    rwa [Set.image_univ_of_surjective e.symm.surjective] at this
  haveI : PreconnectedSpace S := ⟨hu⟩
  exact isPreconnected_iff_preconnectedSpace.mpr this

/-- A non-preconnected set is not an affine image of a preconnected one. -/
theorem ne_affine_image_of_not_isPreconnected {S K : Set ℂ} (hK : IsPreconnected K)
    (hS : ¬ IsPreconnected S) (a b : ℂ) : S ≠ (fun w => a * w + b) '' K := by
  intro h
  apply hS
  rw [h]
  exact hK.image _ (by fun_prop)

/-- Theorem C, topological part: given the certified loop data for a set `S` (an open `U` containing the circle
and disjoint from `S`, and points of `S` inside and outside), neither `S` nor its closure is homeomorphic to, or
an affine image of, any preconnected set (in particular `M`, which is connected by Douady–Hubbard). -/
theorem loop_disconnects {S U : Set ℂ} (c0 : ℂ) (ρ : ℝ) (hU : IsOpen U)
    (hcirc : ∀ c : ℂ, dist c c0 = ρ → c ∈ U) (hSU : Disjoint S U)
    (hin : ∃ c ∈ S, dist c c0 < ρ) (hout : ∃ c ∈ S, ρ < dist c c0) :
    ¬ IsPreconnected S ∧ ¬ IsPreconnected (closure S) := by
  have hcl := closure_misses_circle c0 ρ hU hcirc hSU
  refine ⟨not_isPreconnected_of_loop c0 ρ (fun c hc => hcl c (subset_closure hc)) hin hout, ?_⟩
  obtain ⟨a, ha, ha'⟩ := hin
  obtain ⟨b, hb, hb'⟩ := hout
  exact not_isPreconnected_of_loop c0 ρ hcl ⟨a, subset_closure ha, ha'⟩ ⟨b, subset_closure hb, hb'⟩

end EtaFractal.OP4

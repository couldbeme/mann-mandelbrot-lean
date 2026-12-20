module

public import EtaFractal.Common

@[expose] public section

/-!
# T2. Exact homogeneity of the asymmetric family  (PROOFS.md §2, lines 78–100)

PROOFS.md lines 80–88: "Assume (i) η+, η− are real and positive; (ii) the rule depends on d only through its
direction (η+ iff d ∈ K, with λK = K for all λ > 0 ...); (iii) the start has the form z0 = 1/2 + κ(r, θ)/η+ ...
Then P(η+, η−) = 1/4 + η+^{−2}·Q_θ(r), r = η−/η+, for a set Q_θ(r) that depends only on r and θ. Hence
area(P) = η+^{−4}·G_θ(r), and area(kη+, kη−) = k^{−4}·area(η+, η−) exactly."

Formalized here by a *direct* affine conjugacy `φ(z) = 1/2 + (z − 1/2)/k` between the map with rates
(η+, η−) at parameter c and the map with rates (kη+, kη−) at parameter `σ(c) = 1/4 + (c − 1/4)/k²`.
This route does not use the coordinate y = (z − z−)/s, the principal square root, or the a ↦ −a symmetry,
and needs weaker hypotheses than PROOFS (see `scale_eq`): rates may be any complex numbers, k any nonzero
real, the start any `1/2 + w/k` (w fixed), and c = 1/4 is not excluded.
-/

namespace EtaFractal.Asym

open Complex MeasureTheory Classical

/-- A switching rule that depends on `d` only through its direction. -/
def DirectionOnly (K : ℂ → Prop) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ d : ℂ, K ((l : ℂ) * d) ↔ K d

/-- The half-plane rule `Re(e^{−iθ} d) ≥ 0` (PROOFS.md line 10). -/
def halfPlane (θ : ℝ) (d : ℂ) : Prop := 0 ≤ (exp (-(θ : ℂ) * I) * d).re

theorem halfPlane_directionOnly (θ : ℝ) : DirectionOnly (halfPlane θ) := by
  intro l hl d
  unfold halfPlane
  rw [show exp (-(θ : ℂ) * I) * ((l : ℂ) * d) = (l : ℂ) * (exp (-(θ : ℂ) * I) * d) by ring,
    re_ofReal_mul]
  exact mul_nonneg_iff_of_pos_left hl

/-- `d(z) = z² + c − z`. -/
def dd (c z : ℂ) : ℂ := z ^ 2 + c - z

/-- The asymmetric map `F(z) = z + η(d)·d`, `η = η+` iff `K d`. -/
noncomputable def Fa (K : ℂ → Prop) (ep em c z : ℂ) : ℂ :=
  z + (if K (dd c z) then ep else em) * dd c z

/-- Parameter set: `c` such that the orbit of `z0` is bounded. -/
def Pset (K : ℂ → Prop) (ep em z0 : ℂ) : Set ℂ := {c | BddOrbit (Fa K ep em c) z0}

/-- Parameter rescaling about the cusp. -/
noncomputable def σ (k : ℝ) (c : ℂ) : ℂ := 1 / 4 + (c - 1 / 4) / (k : ℂ) ^ 2

/-- Phase-space rescaling about 1/2. -/
noncomputable def φ (k : ℝ) (z : ℂ) : ℂ := 1 / 2 + (z - 1 / 2) / (k : ℂ)

theorem dd_scale (k : ℝ) (hk : k ≠ 0) (c z : ℂ) :
    dd (σ k c) (φ k z) = (((k ^ 2)⁻¹ : ℝ) : ℂ) * dd c z := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  unfold dd σ φ; push_cast; field_simp; ring

/-- The conjugacy `φ ∘ F_{η+,η−,c} = F_{kη+,kη−,σ(c)} ∘ φ`. -/
theorem semiconj (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em c z : ℂ) :
    φ k (Fa K ep em c z) = Fa K (k * ep) (k * em) (σ k c) (φ k z) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hl : (0 : ℝ) < (k ^ 2)⁻¹ := by positivity
  unfold Fa
  by_cases hd : K (dd c z)
  · have hd' : K (dd (σ k c) (φ k z)) := by rw [dd_scale k hk, hK _ hl]; exact hd
    rw [if_pos hd, if_pos hd', dd_scale k hk]
    unfold φ dd; push_cast; field_simp; ring
  · have hd' : ¬ K (dd (σ k c) (φ k z)) := by rw [dd_scale k hk, hK _ hl]; exact hd
    rw [if_neg hd, if_neg hd', dd_scale k hk]
    unfold φ dd; push_cast; field_simp; ring

theorem mem_scale_iff (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w c : ℂ) :
    σ k c ∈ Pset K (k * ep) (k * em) (1 / 2 + w / k) ↔ c ∈ Pset K ep em (1 / 2 + w) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  unfold Pset BddOrbit
  simp only [Set.mem_setOf_eq]
  have horb : ∀ n, (Fa K (k * ep) (k * em) (σ k c))^[n] (1 / 2 + w / k)
      = (1 / (k : ℂ)) * (Fa K ep em c)^[n] (1 / 2 + w) + (1 / 2 - 1 / (2 * k)) := by
    intro n
    have h0 : φ k (1 / 2 + w) = 1 / 2 + w / k := by unfold φ; ring
    rw [← h0, ← orbit_semiconj (φ k) (Fa K ep em c) (Fa K (k * ep) (k * em) (σ k c))
      (semiconj K hK k hk ep em c) n]
    unfold φ; field_simp; ring
  simp only [horb]
  exact bdd_affine_iff _ _ (by simpa using hk') _

/-- **Homogeneity (set form).** For a direction-only rule and real `k ≠ 0`:
`P(kη+, kη−; start 1/2 + w/k) = σ_k '' P(η+, η−; start 1/2 + w)`, with `σ_k(c) = 1/4 + (c − 1/4)/k²`. -/
theorem scale_eq (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    Pset K (k * ep) (k * em) (1 / 2 + w / k) = σ k '' Pset K ep em (1 / 2 + w) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  ext c'
  constructor
  · intro h
    refine ⟨1 / 4 + (k : ℂ) ^ 2 * (c' - 1 / 4), ?_, ?_⟩
    · rw [← mem_scale_iff K hK k hk]
      convert h using 1
      unfold σ; field_simp; ring
    · unfold σ; field_simp; ring
  · rintro ⟨c, hc, rfl⟩
    exact (mem_scale_iff K hK k hk ep em w c).2 hc

/-- **PROOFS §2 form.** For real `η+ > 0`, with `r = η−/η+` and start `1/2 + κ/η+`:
`P(η+, r η+) = 1/4 + η+^{−2}·Q(r)` where `Q(r) = P(1, r; start 1/2 + κ) − 1/4` depends on `r` (and the rule, κ) only. -/
theorem P_eq_scaled_Q (K : ℂ → Prop) (hK : DirectionOnly K) (ep : ℝ) (hep : 0 < ep) (r κ : ℂ) :
    Pset K ep (r * ep) (1 / 2 + κ / ep) = σ ep '' Pset K 1 r (1 / 2 + κ) := by
  have := scale_eq K hK ep hep.ne' 1 r κ
  simpa [mul_comm] using this

/-- **Area scaling.** `area P(kη+, kη−) = k^{−4} · area P(η+, η−)`. -/
theorem area_scale (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    volume (Pset K (k * ep) (k * em) (1 / 2 + w / k))
      = ENNReal.ofReal ((k ^ 2)⁻¹ ^ 2) * volume (Pset K ep em (1 / 2 + w)) := by
  rw [scale_eq K hK k hk]
  have hmap : σ k = ⇑(AffineMap.homothety (1 / 4 : ℂ) ((k ^ 2)⁻¹ : ℝ)) := by
    funext c
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    unfold σ; push_cast; ring
  rw [hmap, Measure.addHaar_image_homothety, Complex.finrank_real_complex]
  congr 2
  rw [abs_of_pos (by positivity)]

/-- The half-plane rules satisfy the hypothesis, so the theorems apply to every θ. -/
example (θ k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    volume (Pset (halfPlane θ) (k * ep) (k * em) (1 / 2 + w / k))
      = ENNReal.ofReal ((k ^ 2)⁻¹ ^ 2) * volume (Pset (halfPlane θ) ep em (1 / 2 + w)) :=
  area_scale _ (halfPlane_directionOnly θ) k hk ep em w

end EtaFractal.Asym

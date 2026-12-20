module

public import Mathlib

@[expose] public section

/-!
# A sign-switched Mann–Mandelbrot family: the statements

For `c ∈ ℂ` and step sizes `η₊, η₋` the paper studies the map

  `F(z) = z + η(d) · d`,  `d = d(z) = z² + c − z`,

where `η(d) = η₊` if `Re(e^{−iθ} d) ≥ 0` and `η(d) = η₋` otherwise, and the parameter set
`P = {c : the orbit (Fⁿ(z₀))ₙ is bounded}`. For `η₊ = η₋ = η` this is the Mann iteration of `z² + c`.
For `η₊ ≠ η₋` the map is discontinuous.

This file states eight results of the paper (A. Zhuravlyova, *A sign-switched Mann–Mandelbrot family*,
Zenodo, doi:10.5281/zenodo.24477797): exact homogeneity of the two-rate family and its area law
(Theorem 4.2), discontinuity and non-conjugacy (Theorem 5.1), and, on the real line, the invariant interval
(Theorem 6.1(3)), the exact bounded set of the vertex orbit (Theorem 8.1), and the exact answer for the orbit of
`0` with its least bounded parameter (Theorems 8.4(1,2) and 8.5(1)). Theorem numbers are those of the
paper's first version; the second version leaves these statements unchanged.

The definitions below are those of the formalization; each docstring gives the paper's notation. Lean writes
`ep` for `η₊` and `em` for `η₋`.
-/

namespace EtaFractal

/-- The forward orbit of `z0` under `f` is bounded: there is `R` with `‖fⁿ(z0)‖ ≤ R` for all `n ∈ ℕ`. -/
def BddOrbit {E : Type*} [Norm E] (f : E → E) (z0 : E) : Prop :=
  ∃ R : ℝ, ∀ n : ℕ, ‖f^[n] z0‖ ≤ R

end EtaFractal

namespace EtaFractal.Asym

open Complex MeasureTheory Classical

/-- A switching rule "`η₊` iff `K d`" is *direction-only* if `K (λ d) ↔ K d` for every real `λ > 0`. -/
def DirectionOnly (K : ℂ → Prop) : Prop :=
  ∀ l : ℝ, 0 < l → ∀ d : ℂ, K ((l : ℂ) * d) ↔ K d

/-- The half-plane rule of angle `θ`: `Re(e^{−iθ} d) ≥ 0` (ties go to `η₊`). -/
def halfPlane (θ : ℝ) (d : ℂ) : Prop := 0 ≤ (exp (-(θ : ℂ) * I) * d).re

/-- `d(z) = z² + c − z`. -/
def dd (c z : ℂ) : ℂ := z ^ 2 + c - z

/-- The two-rate map `F(z) = z + η(d) d`, with `η = ep` if `K (d(z))` holds and `η = em` otherwise. -/
noncomputable def Fa (K : ℂ → Prop) (ep em c z : ℂ) : ℂ :=
  z + (if K (dd c z) then ep else em) * dd c z

/-- The parameter set `P_K(ep, em; z0)`: the `c` for which the orbit of `z0` under `F` is bounded. -/
def Pset (K : ℂ → Prop) (ep em z0 : ℂ) : Set ℂ := {c | BddOrbit (Fa K ep em c) z0}

end EtaFractal.Asym

namespace EtaFractal.OneD

/-- The real map `g(x) = x + η(d) d`, `d = x² + c − x`, with `η = ep` if `d ≥ 0` and `η = em` if `d < 0`.
It is `F` restricted to the real line for real `c`, real rates and the rule `θ = 0`. -/
noncomputable def g (ep em c x : ℝ) : ℝ :=
  x + (if 0 ≤ x ^ 2 + c - x then ep else em) * (x ^ 2 + c - x)

/-- `s* = 1/η₋ + 2/√(η₊ η₋)`. -/
noncomputable def sstar (ep em : ℝ) : ℝ := 1 / em + 2 / Real.sqrt (ep * em)

/-- `c_min = 1/4 − (s*)²/4`. -/
noncomputable def cmin (ep em : ℝ) : ℝ := 1 / 4 - (1 / em + 2 / Real.sqrt (ep * em)) ^ 2 / 4

end EtaFractal.OneD

namespace MannMandelbrot

open MeasureTheory EtaFractal EtaFractal.Asym EtaFractal.OneD

/-- **Exact homogeneity** (Theorem 4.2(1)). For a direction-only rule `K`, complex rates `ep, em`, any
`w ∈ ℂ` and real `k ≠ 0`: `P_K(k ep, k em; 1/2 + w/k) = σ_k(P_K(ep, em; 1/2 + w))`, where
`σ_k(c) = 1/4 + (c − 1/4)/k²` scales about the cusp `1/4`. -/
theorem homogeneity (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    Pset K (k * ep) (k * em) (1 / 2 + w / k)
      = (fun c : ℂ => 1 / 4 + (c - 1 / 4) / (k : ℂ) ^ 2) '' Pset K ep em (1 / 2 + w) := by
  sorry

/-- **Area law** (Theorem 4.2(3)). Under the same hypotheses,
`area P_K(k ep, k em; 1/2 + w/k) = k⁻⁴ · area P_K(ep, em; 1/2 + w)`, for Lebesgue measure on `ℂ ≅ ℝ²`. -/
theorem area_scaling (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    volume (Pset K (k * ep) (k * em) (1 / 2 + w / k))
      = ENNReal.ofReal ((k ^ 2)⁻¹ ^ 2) * volume (Pset K ep em (1 / 2 + w)) := by
  sorry

/-- **Discontinuity** (Theorem 5.1(1)). For the half-plane rule of angle `θ` and `ep ≠ em`, the map `F` is not
continuous at any point `z0` of the switching line `Re(e^{−iθ} d) = 0` where `d(z0) ≠ 0`. -/
theorem discontinuous_on_switching_line (θ : ℝ) (ep em c z0 : ℂ) (hne : ep ≠ em)
    (hS : (Complex.exp (-(θ : ℂ) * Complex.I) * dd c z0).re = 0) (hd : dd c z0 ≠ 0) :
    ¬ ContinuousAt (Fa (halfPlane θ) ep em c) z0 := by
  sorry

/-- **Non-conjugacy** (Theorem 5.1(3)). For `ep ≠ em`, every `c` and every `θ`, there is no homeomorphism `h`
of `ℂ` and continuous `P : ℂ → ℂ` with `h ∘ F = P ∘ h`. -/
theorem not_topologically_conjugate (θ : ℝ) (ep em c : ℂ) (hne : ep ≠ em) :
    ¬ ∃ (h : ℂ ≃ₜ ℂ) (P : ℂ → ℂ), Continuous P ∧ ∀ z, h (Fa (halfPlane θ) ep em c z) = P (h z) := by
  sorry

/-- **The invariant interval** (Theorem 6.1(3)). Let `ep, em > 0`, `s ≥ 0` and `c = (1 − s²)/4` (so
`s = √(1 − 4c)` and the fixed points are `x∓ = (1 ∓ s)/2`). The real map `g` sends
`I = [x₋ − 1/η₊, x₊]` into itself if and only if `s ≤ s*`, that is, iff `c ≥ c_min`. -/
theorem invariant_interval_iff (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) :
    (∀ x ∈ Set.Icc ((1 - s) / 2 - 1 / ep) ((1 + s) / 2),
        g ep em ((1 - s ^ 2) / 4) x ∈ Set.Icc ((1 - s) / 2 - 1 / ep) ((1 + s) / 2))
      ↔ s ≤ sstar ep em := by
  sorry

/-- **The vertex orbit, exactly** (Theorem 8.1). For `ep, em > 0` and real `c`, the orbit under `g` of the
vertex `z_t = (η₋ − 1)/(2 η₋)` of the `η₋` branch is bounded if and only if
`c ≤ 1/4`, `c_min ≤ c` and `1/η₋ − 2/η₊ ≤ √(1 − 4c)`. -/
theorem vertex_orbit_bounded_iff (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    BddOrbit (g ep em c) ((em - 1) / (2 * em)) ↔
      (c ≤ 1 / 4 ∧ cmin ep em ≤ c ∧ 1 / em - 2 / ep ≤ Real.sqrt (1 - 4 * c)) := by
  sorry

/-- **The orbit of 0, exactly** (Theorem 8.4(2)). For `ep, em > 0`, the set of real `c` for which the orbit of
`0` under `g` is bounded equals `[c_min, 1/4]` if and only if `η₋ = 1` and `η₊ ≤ 2`. -/
theorem orbit_zero_bounded_set_eq_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    (∀ c, BddOrbit (g ep em c) 0 ↔ c ∈ Set.Icc (cmin ep em) (1 / 4)) ↔ (em = 1 ∧ ep ≤ 2) := by
  sorry

/-- **The least bounded parameter for the orbit of 0** (Theorems 8.4(1) and 8.5(1)). For `ep, em > 0` let
`s₁ = (1 + √((1 − η₋)² + 4 η₋/η₊)) / η₋` and `c₁ = (1 − s₁²)/4`. Then `c₁` is the least real `c` for which the
orbit of `0` under `g` is bounded, and `c₁ < c_min` whenever `η₋ ≠ 1`. -/
theorem orbit_zero_least_parameter (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    let s₁ := (1 + Real.sqrt ((1 - em) ^ 2 + 4 * em / ep)) / em
    let c₁ := (1 - s₁ ^ 2) / 4
    IsLeast {c | BddOrbit (g ep em c) 0} c₁ ∧ (em ≠ 1 → c₁ < cmin ep em) := by
  sorry

end MannMandelbrot

module

public import Mathlib
public import EtaFractal

@[expose] public section

/-!
# A sign-switched Mann–Mandelbrot family: the proofs

Each theorem of `Challenge.lean` is proved here from the corresponding theorem of the development in
`EtaFractal/`. The definitions used by the statements (`BddOrbit`, `DirectionOnly`, `halfPlane`, `dd`, `Fa`,
`Pset`, `g`, `sstar`, `cmin`) are those of the development, with the same names and bodies as in
`Challenge.lean`; Comparator checks that they agree.
-/

namespace MannMandelbrot

open MeasureTheory EtaFractal EtaFractal.Asym EtaFractal.OneD

theorem homogeneity (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    Pset K (k * ep) (k * em) (1 / 2 + w / k)
      = (fun c : ℂ => 1 / 4 + (c - 1 / 4) / (k : ℂ) ^ 2) '' Pset K ep em (1 / 2 + w) :=
  EtaFractal.Asym.scale_eq K hK k hk ep em w

theorem area_scaling (K : ℂ → Prop) (hK : DirectionOnly K) (k : ℝ) (hk : k ≠ 0) (ep em w : ℂ) :
    volume (Pset K (k * ep) (k * em) (1 / 2 + w / k))
      = ENNReal.ofReal ((k ^ 2)⁻¹ ^ 2) * volume (Pset K ep em (1 / 2 + w)) :=
  EtaFractal.Asym.area_scale K hK k hk ep em w

theorem discontinuous_on_switching_line (θ : ℝ) (ep em c z0 : ℂ) (hne : ep ≠ em)
    (hS : (Complex.exp (-(θ : ℂ) * Complex.I) * dd c z0).re = 0) (hd : dd c z0 ≠ 0) :
    ¬ ContinuousAt (Fa (halfPlane θ) ep em c) z0 :=
  EtaFractal.Disc.not_continuousAt θ ep em c z0 hne hS hd

theorem not_topologically_conjugate (θ : ℝ) (ep em c : ℂ) (hne : ep ≠ em) :
    ¬ ∃ (h : ℂ ≃ₜ ℂ) (P : ℂ → ℂ), Continuous P ∧ ∀ z, h (Fa (halfPlane θ) ep em c z) = P (h z) :=
  EtaFractal.Disc.not_topologically_conjugate θ ep em c hne

theorem invariant_interval_iff (ep em s : ℝ) (hep : 0 < ep) (hem : 0 < em) (hs : 0 ≤ s) :
    (∀ x ∈ Set.Icc ((1 - s) / 2 - 1 / ep) ((1 + s) / 2),
        g ep em ((1 - s ^ 2) / 4) x ∈ Set.Icc ((1 - s) / 2 - 1 / ep) ((1 + s) / 2))
      ↔ s ≤ sstar ep em :=
  EtaFractal.OneD.inv_iff ep em s hep hem hs

theorem vertex_orbit_bounded_iff (ep em c : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    BddOrbit (g ep em c) ((em - 1) / (2 * em)) ↔
      (c ≤ 1 / 4 ∧ cmin ep em ≤ c ∧ 1 / em - 2 / ep ≤ Real.sqrt (1 - 4 * c)) :=
  EtaFractal.OneD.vertex_bdd_iff_c ep em c hep hem

theorem orbit_zero_bounded_set_eq_iff (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    (∀ c, BddOrbit (g ep em c) 0 ↔ c ∈ Set.Icc (cmin ep em) (1 / 4)) ↔ (em = 1 ∧ ep ≤ 2) :=
  EtaFractal.OneD.op1_iff ep em hep hem

theorem orbit_zero_least_parameter (ep em : ℝ) (hep : 0 < ep) (hem : 0 < em) :
    let s₁ := (1 + Real.sqrt ((1 - em) ^ 2 + 4 * em / ep)) / em
    let c₁ := (1 - s₁ ^ 2) / 4
    IsLeast {c | BddOrbit (g ep em c) 0} c₁ ∧ (em ≠ 1 → c₁ < cmin ep em) := by
  intro s₁ c₁
  exact ⟨EtaFractal.OneD.c1_isLeast ep em hep hem, EtaFractal.OneD.c1_lt_cmin ep em hep hem⟩

end MannMandelbrot

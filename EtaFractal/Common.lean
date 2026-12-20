module

public import Mathlib

@[expose] public section

/-!
# Shared definitions for the eta-fractal formalization

`BddOrbit f z0` : the forward orbit of `z0` under `f` is bounded.
`bdd_affine_iff` : boundedness of a sequence is unchanged by an affine change `x ↦ a x + b`, `a ≠ 0`.
-/

namespace EtaFractal

/-- The forward orbit of `z0` under `f` is bounded. -/
def BddOrbit {E : Type*} [Norm E] (f : E → E) (z0 : E) : Prop :=
  ∃ R : ℝ, ∀ n : ℕ, ‖f^[n] z0‖ ≤ R

lemma bdd_affine_iff {K : Type*} [NormedField K] (a b : K) (ha : a ≠ 0) (x : ℕ → K) :
    (∃ R : ℝ, ∀ n, ‖a * x n + b‖ ≤ R) ↔ (∃ R : ℝ, ∀ n, ‖x n‖ ≤ R) := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨(R + ‖b‖) / ‖a‖, fun n => ?_⟩
    rw [le_div_iff₀ ha']
    have h1 : x n * a = (a * x n + b) - b := by ring
    calc ‖x n‖ * ‖a‖ = ‖x n * a‖ := (norm_mul _ _).symm
      _ = ‖(a * x n + b) - b‖ := by rw [h1]
      _ ≤ ‖a * x n + b‖ + ‖b‖ := norm_sub_le _ _
      _ ≤ R + ‖b‖ := by linarith [hR n]
  · rintro ⟨R, hR⟩
    refine ⟨‖a‖ * R + ‖b‖, fun n => ?_⟩
    calc ‖a * x n + b‖ ≤ ‖a * x n‖ + ‖b‖ := norm_add_le _ _
      _ = ‖a‖ * ‖x n‖ + ‖b‖ := by rw [norm_mul]
      _ ≤ ‖a‖ * R + ‖b‖ := by gcongr; exact hR n

/-- An orbit semiconjugacy `φ ∘ f = g ∘ φ` transports orbits. -/
lemma orbit_semiconj {α β : Type*} (φ : α → β) (f : α → α) (g : β → β)
    (h : ∀ z, φ (f z) = g (φ z)) (n : ℕ) (z : α) : φ (f^[n] z) = g^[n] (φ z) :=
  (Function.Semiconj.iterate_right (f := φ) (ga := f) (gb := g) h n) z

end EtaFractal

module

public import EtaFractal.Common

@[expose] public section

/-!
# T1. Symmetric case η+ = η− = η  (PROOFS.md §1a–1c, lines 22–40)

PROOFS.md line 24: "Let h(z) = ηz + (1 − η)/2 and C = η²c + (1 − η²)/4. Then h(F(z)) = h(z)² + C."
PROOFS.md line 30: "The c → C map is C − 1/4 = η²(c − 1/4)".
PROOFS.md lines 34–38 (1b): "h(z_crit) = 0 for z_crit = −(1 − η)/(2η) ... P_η^crit = 1/4 + η^{−2}·(M − 1/4)."
PROOFS.md line 40 (1c): "area(P_η^crit) = A_M / η⁴ exactly."

The conjugacy identity holds over any field of characteristic zero (so for real and complex η),
and needs no hypothesis η ≠ 0; η ≠ 0 is needed only for `h` to be a bijection (1b).
-/

namespace EtaFractal.Symmetric

open MeasureTheory

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- The symmetric update map `F(z) = z + η (z² + c − z)`. -/
def F (η c z : K) : K := z + η * (z ^ 2 + c - z)

/-- The affine conjugating map `h(z) = η z + (1 − η)/2`. -/
def h (η z : K) : K := η * z + (1 - η) / 2

/-- The quadratic-family parameter `C = η² c + (1 − η²)/4`. -/
def Cpar (η c : K) : K := η ^ 2 * c + (1 - η ^ 2) / 4

/-- The quadratic family `w ↦ w² + C`. -/
def quad (C w : K) : K := w ^ 2 + C

/-- **1a.** `h ∘ F = quad C ∘ h`. -/
theorem conj (η c z : K) : h η (F η c z) = (h η z) ^ 2 + Cpar η c := by
  unfold h F Cpar; ring

/-- **1a.** The parameter change is the scaling by `η²` about the cusp `1/4`. -/
theorem Cpar_sub_quarter (η c : K) : Cpar η c - 1 / 4 = η ^ 2 * (c - 1 / 4) := by
  unfold Cpar; ring

/-- Orbits correspond: `h (Fⁿ z) = quadⁿ (h z)`. -/
theorem conj_iterate (η c : K) (n : ℕ) (z : K) :
    h η ((F η c)^[n] z) = (quad (Cpar η c))^[n] (h η z) :=
  orbit_semiconj (h η) (F η c) (quad (Cpar η c)) (fun z => by rw [conj]; rfl) n z

/-- The critical point of `F`. -/
def zcrit (η : K) : K := -(1 - η) / (2 * η)

theorem h_zcrit (η : K) (hη : η ≠ 0) : h η (zcrit η) = 0 := by
  unfold h zcrit; field_simp; ring

end Field

/-- The Mandelbrot set, defined by bounded critical orbit. -/
def Mandelbrot : Set ℂ := {C | BddOrbit (quad C) 0}

/-- Parameter set of the symmetric map with the critical start. -/
def Pcrit (η : ℂ) : Set ℂ := {c | BddOrbit (F η c) (zcrit η)}

theorem mem_Pcrit_iff (η c : ℂ) (hη : η ≠ 0) : c ∈ Pcrit η ↔ Cpar η c ∈ Mandelbrot := by
  unfold Pcrit Mandelbrot BddOrbit
  simp only [Set.mem_setOf_eq]
  rw [← bdd_affine_iff η ((1 - η) / 2) hη (fun n => (F η c)^[n] (zcrit η))]
  have : ∀ n, η * (F η c)^[n] (zcrit η) + (1 - η) / 2 = (quad (Cpar η c))^[n] 0 := by
    intro n
    have := conj_iterate η c n (zcrit η)
    rw [h_zcrit η hη] at this
    rw [← this]; rfl
  simp only [this]

/-- **1b.** `P_η^crit = 1/4 + η⁻²·(M − 1/4)`. -/
theorem Pcrit_eq (η : ℂ) (hη : η ≠ 0) :
    Pcrit η = (fun C => 1 / 4 + (η ^ 2)⁻¹ * (C - 1 / 4)) '' Mandelbrot := by
  ext c
  rw [mem_Pcrit_iff η c hη]
  constructor
  · intro hc
    refine ⟨Cpar η c, hc, ?_⟩
    unfold Cpar; field_simp; ring
  · rintro ⟨C, hC, rfl⟩
    convert hC using 1
    unfold Cpar; field_simp; ring

/-- **1c.** For real `η ≠ 0`, `area(P_η^crit) = η⁻⁴ · area(M)` (Lebesgue measure on `ℂ ≅ ℝ²`). -/
theorem area_Pcrit (η : ℝ) (hη : η ≠ 0) :
    volume (Pcrit (η : ℂ)) = ENNReal.ofReal ((η ^ 2)⁻¹ ^ 2) * volume Mandelbrot := by
  have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη
  rw [Pcrit_eq _ hη']
  have hmap : (fun C : ℂ => 1 / 4 + ((η : ℂ) ^ 2)⁻¹ * (C - 1 / 4)) =
      ⇑(AffineMap.homothety (1 / 4 : ℂ) ((η ^ 2)⁻¹ : ℝ)) := by
    funext C
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, Complex.real_smul]
    push_cast; ring
  rw [hmap, Measure.addHaar_image_homothety, Complex.finrank_real_complex]
  congr 2
  rw [abs_of_pos (by positivity)]

end EtaFractal.Symmetric

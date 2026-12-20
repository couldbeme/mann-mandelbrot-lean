module

public import EtaFractal.OP4
public import EtaFractal.T4Dominance
public import EtaFractal.OP1

@[expose] public section

/-!
# OP4, real slice membership (Lemma 4, membership half)

The outside points of the disconnection certificates (Theorem C) are real parameters in the slice
`[c_min, c_top]`. This module turns the OP1 vertex theorem (`OneD.vertex_bdd_iff_c`) and the real restriction
(`OneD.bddOrbit_real_iff`) into membership in `P_r` for the complex map `G r` of `EtaFractal.OP4`, and checks the
instance `r = 1/4`, `c = -1` used in the paper.
-/

namespace EtaFractal.OP4

open Complex EtaFractal.Asym

/-- Real parameters allowed by the vertex theorem have bounded critical-type orbit for the complex map. -/
theorem slice_mem (r : ℝ) (hr : 0 < r) (c : ℝ) (h1 : c ≤ 1 / 4) (h2 : OneD.cmin 1 r ≤ c)
    (h3 : 1 / r - 2 ≤ Real.sqrt (1 - 4 * c)) : BddOrbit (G r (c : ℂ)) (zt r) := by
  have hv := (OneD.vertex_bdd_iff_c 1 r c one_pos hr).2 ⟨h1, h2, by simpa using h3⟩
  rw [OneD.bddOrbit_real_iff] at hv
  have hz : (((r - 1) / (2 * r) : ℝ) : ℂ) = zt r := by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold zt; push_cast; field_simp
  have h1c : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  unfold G
  rw [← hz, ← h1c]
  exact hv

/-- The instance used for Theorem C at `r = 1/4`: `c = -1` lies in `P_{1/4}`. -/
theorem minus_one_mem_quarter : BddOrbit (G (1 / 4) ((-1 : ℝ) : ℂ)) (zt (1 / 4)) := by
  apply slice_mem (1 / 4) (by norm_num) (-1) (by norm_num)
  · -- cmin 1 (1/4) = 1/4 - (4 + 4)^2/4 = -63/4
    unfold OneD.cmin
    have hs : Real.sqrt (1 * (1 / 4)) = 1 / 2 := by
      rw [show (1 : ℝ) * (1 / 4) = (1 / 2) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [hs]; norm_num
  · -- 1/(1/4) - 2 = 2 ≤ sqrt 5
    rw [show (1 : ℝ) / (1 / 4) - 2 = 2 by norm_num]
    rw [show (1 : ℝ) - 4 * (-1) = 5 by norm_num]
    calc (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)

end EtaFractal.OP4

module

public import Mathlib

@[expose] public section

/-!
# Open Problem 3: lemmas for the boundary of the main region (preprint/op/OP3/PROOF-OP3.md)

* `local_identity` : Lemma 1.1, `d(z + η d) = d · (1 − η s + 2η(z − z−) + η² d)` with `c = (1 − s²)/4`.
* `im_mu_pos`, `cot_arg_strict_anti` : Lemma 1.2, for `Im s < 0` both multipliers `1 − η s` lie in the upper half
  plane and `Re μ / Im μ` is strictly decreasing in `η` (so `arg μ` is strictly increasing in `η`).
* `at_most_one_hit` : Lemma 3.4, for `1, α, β` rationally independent, `a α + b β ∉ (1/2) ℤ` for `a, b ∈ ℕ`,
  `a + b ≥ 1`.
* `run_length` : Prop. 4.2, on `E_k` a run of `−` steps started in `[1/2, 1/2 + α]` stays in `(1/2, 1)` for
  `1 ≤ j ≤ k` and leaves past `1` at step `k + 1`, landing in `(0, β)`.
* `Ek_cancel`, `Ek_sign_iff` : Prop. 4.2, the cancellation identity used for bounded deviation and the sign form of
  the boundary piece.
-/

namespace EtaFractal.OP3

/-- Lemma 1.1 (exact local form near `z−`). -/
theorem local_identity (s z η : ℂ) :
    (z + η * (z ^ 2 + (1 - s ^ 2) / 4 - z)) ^ 2 + (1 - s ^ 2) / 4 - (z + η * (z ^ 2 + (1 - s ^ 2) / 4 - z))
      = (z ^ 2 + (1 - s ^ 2) / 4 - z) *
        (1 - η * s + 2 * η * (z - (1 - s) / 2) + η ^ 2 * (z ^ 2 + (1 - s ^ 2) / 4 - z)) := by
  ring

/-- Lemma 1.2 (a): `Im s < 0`, `η > 0` give `Im (1 − η s) > 0`. -/
theorem im_mu_pos (s : ℂ) (η : ℝ) (hη : 0 < η) (hs : s.im < 0) : 0 < (1 - (η : ℂ) * s).im := by
  simp [Complex.sub_im, Complex.mul_im]
  nlinarith

/-- Lemma 1.2 (b): `Re μ / Im μ` is strictly decreasing in `η` (`μ = 1 − η s`, `Im s < 0`). -/
theorem cot_arg_strict_anti (s : ℂ) (η₁ η₂ : ℝ) (h₁ : 0 < η₁) (h₁₂ : η₁ < η₂) (hs : s.im < 0) :
    (1 - (η₂ : ℂ) * s).re / (1 - (η₂ : ℂ) * s).im < (1 - (η₁ : ℂ) * s).re / (1 - (η₁ : ℂ) * s).im := by
  have h₂ : 0 < η₂ := lt_trans h₁ h₁₂
  have e : ∀ η : ℝ, 0 < η → (1 - (η : ℂ) * s).re / (1 - (η : ℂ) * s).im = (1 / η - s.re) / (-s.im) := by
    intro η hη
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, Complex.one_im, Complex.mul_im, zero_mul, sub_zero, zero_sub, add_zero]
    have : -(η * s.im) ≠ 0 := by
      have : 0 < -(η * s.im) := by nlinarith
      exact ne_of_gt this
    field_simp
  rw [e η₂ h₂, e η₁ h₁]
  have hden : 0 < -s.im := by linarith
  apply div_lt_div_of_pos_right _ hden
  have : 1 / η₂ < 1 / η₁ := one_div_lt_one_div_of_lt h₁ h₁₂
  linarith

/-- Lemma 3.4: no closure chain meets `{0, 1/2}` twice when `1, α, β` are rationally independent. -/
theorem at_most_one_hit (α β : ℝ)
    (hind : ∀ a b c : ℤ, (a : ℝ) * α + (b : ℝ) * β + (c : ℝ) = 0 → a = 0 ∧ b = 0)
    (A B : ℕ) (hAB : A + B ≠ 0) (m : ℤ) : (A : ℝ) * α + (B : ℝ) * β ≠ (m : ℝ) / 2 := by
  intro h
  have h2 := hind (2 * A) (2 * B) (-m) (by push_cast; linarith)
  omega

/-- Prop. 4.2, run length on `E_k`. -/
theorem run_length (α β x : ℝ) (k : ℕ) (hα : 0 < α) (hβk : 1 / (2 * ((k : ℝ) + 1)) < β)
    (hαk : α + (k : ℝ) * β < 1 / 2) (hx₁ : 1 / 2 ≤ x) (hx₂ : x ≤ 1 / 2 + α) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k → 1 / 2 < x + (j : ℝ) * β ∧ x + (j : ℝ) * β < 1) ∧
      1 < x + ((k : ℝ) + 1) * β ∧ x + ((k : ℝ) + 1) * β < 1 + β := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hβ : 0 < β := lt_of_le_of_lt (by positivity) hβk
  have hkb : 1 / 2 < ((k : ℝ) + 1) * β := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * ((k : ℝ) + 1))).1 hβk
    nlinarith
  refine ⟨fun j hj hjk => ⟨?_, ?_⟩, ?_, ?_⟩
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  · have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    nlinarith
  · linarith
  · nlinarith

/-- Prop. 4.2, the cancellation `(1 − q)(k + 1) = q (1 − (k + 1) β) / α`. -/
theorem Ek_cancel (α β : ℝ) (k : ℕ) (hα : α ≠ 0)
    (hD : 1 - ((k : ℝ) + 1) * β + ((k : ℝ) + 1) * α ≠ 0) :
    let q := ((k : ℝ) + 1) * α / (1 - ((k : ℝ) + 1) * β + ((k : ℝ) + 1) * α)
    (1 - q) * ((k : ℝ) + 1) = q * (1 - ((k : ℝ) + 1) * β) / α := by
  intro q
  simp only [q]
  field_simp
  ring

/-- Prop. 4.2, sign form of the boundary piece (denominator positive). -/
theorem Ek_sign_iff (α β lp lm : ℝ) (k : ℕ)
    (hD : 0 < 1 - ((k : ℝ) + 1) * β + ((k : ℝ) + 1) * α) :
    let q := ((k : ℝ) + 1) * α / (1 - ((k : ℝ) + 1) * β + ((k : ℝ) + 1) * α)
    ((1 - q) * lp + q * lm < 0 ↔ (1 - ((k : ℝ) + 1) * β) * lp + ((k : ℝ) + 1) * α * lm < 0) := by
  intro q
  have e : (1 - q) * lp + q * lm =
      ((1 - ((k : ℝ) + 1) * β) * lp + ((k : ℝ) + 1) * α * lm) /
        (1 - ((k : ℝ) + 1) * β + ((k : ℝ) + 1) * α) := by
    simp only [q]; field_simp; ring
  rw [e, div_lt_iff₀ hD, zero_mul]

end EtaFractal.OP3

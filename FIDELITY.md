# Fidelity: Challenge.lean against the paper

Paper: A. Zhuravlyova, *A sign-switched Mann–Mandelbrot family*, Zenodo, doi:10.5281/zenodo.24477797, version 1
(November 2026). Theorem and section numbers below are those of version 1. A second version is in preparation; it
leaves the text of every statement used here unchanged (compared block by block: Theorems 4.2, 5.1, 6.1, 8.1, 8.4
and 8.5). Lean names `ep`, `em` stand for the paper's `η₊`, `η₋`.

## Definitions

| Challenge.lean | Paper | Agreement |
|---|---|---|
| `EtaFractal.BddOrbit f z0` := `∃ R, ∀ n, ‖fⁿ z0‖ ≤ R` | "the orbit (Fⁿ(z₀))ₙ is bounded" (Introduction, definition of P) | same; `n` runs over ℕ, including `n = 0` |
| `EtaFractal.Asym.dd c z` := `z² + c − z` | `d = d(z) = z² + c − z` (equation (1)) | same |
| `EtaFractal.Asym.halfPlane θ d` := `0 ≤ Re(exp(−iθ) d)` | rule `Re(e^{−iθ} d) ≥ 0` selects `η₊` (equation (1)) | same, ties go to `η₊` as in the paper |
| `EtaFractal.Asym.DirectionOnly K` | Definition before Theorem 4.2: "`K(λd) ⇔ K(d)` for all real `λ > 0`" | same |
| `EtaFractal.Asym.Fa K ep em c z` := `z + (if K (d) then ep else em) · d` | `F(z) = z + η(d) d` with the rule "η₊ iff K(d)" (Section 4) | same; with `K = halfPlane θ` it is equation (1) |
| `EtaFractal.Asym.Pset K ep em z0` := `{c | BddOrbit (Fa K ep em c) z0}` | `P_K(η₊, η₋; z₀) = {c : (Fⁿ(z₀))ₙ bounded}` | same |
| `EtaFractal.OneD.g ep em c x` := `x + (if 0 ≤ x² + c − x then ep else em) · (x² + c − x)` | Section 6: for real `c`, real rates and `θ = 0` the rule is `d ≥ 0`; "write `g` for the real map" | same |
| `EtaFractal.OneD.sstar ep em` := `1/em + 2/√(ep·em)` | `s* = 1/η₋ + 2/√(η₊η₋)` (Section 6) | same |
| `EtaFractal.OneD.cmin ep em` := `1/4 − (1/em + 2/√(ep·em))²/4` | `c_min = 1/4 − (s*)²/4` | same |
| `let s₁ := …`, `let c₁ := …` in `orbit_zero_least_parameter` | `s₁ = (1 + √((1 − η₋)² + 4η₋/η₊))/η₋`, `c₁ = (1 − s₁²)/4` (Theorem 8.4(1)) | same; written inline in the statement (the development's `OneD.s1`, `OneD.c1` have these bodies) |
| inline `fun c => 1/4 + (c − 1/4)/k²` | `σ_k(c) = 1/4 + (c − 1/4)/k²` (Theorem 4.2) | same |
| inline `Set.Icc ((1 − s)/2 − 1/ep) ((1 + s)/2)` | `I = [x₋ − 1/η₊, x₊]`, `x∓ = (1 ∓ s)/2` (Section 6) | same |
| `MeasureTheory.volume` on `ℂ` | "Areas below are Lebesgue measure on ℂ ≅ ℝ²" (Section 2) | Mathlib's volume on `ℂ` is Lebesgue measure transported from `ℝ²`; for a set not known to be measurable it is the outer measure, and the identity holds for every set |

`Real.sqrt` is Mathlib's square root (0 on negative arguments); every use is at a non-negative argument or inside a
condition `c ≤ 1/4`, as in the paper.

## Compared theorems

| Lean (`MannMandelbrot.`) | Paper | Agreement |
|---|---|---|
| `homogeneity` | Theorem 4.2(1): `K` direction-only, `η₊, η₋, w ∈ ℂ`, `k ∈ ℝ∖{0}`: `P_K(kη₊, kη₋; 1/2 + w/k) = σ_k(P_K(η₊, η₋; 1/2 + w))` | same hypotheses and conclusion. The paper's version 2 adds a complex-`k` form (rule angle turned by `−2 arg k`); it is not formalized and not claimed here |
| `area_scaling` | Theorem 4.2(3): `area P_K(kη₊, kη₋; 1/2 + w/k) = k⁻⁴ area P_K(η₊, η₋; 1/2 + w)` | same; `(k²)⁻²` is `k⁻⁴` |
| `discontinuous_on_switching_line` | Theorem 5.1(1): `η₊ ≠ η₋` (complex rates allowed), rule `Re(e^{−iθ}d) ≥ 0`: `F` is not continuous at any `z` with `Re(e^{−iθ}d(z)) = 0` and `d(z) ≠ 0` | same |
| `not_topologically_conjugate` | Theorem 5.1(3): no homeomorphism `ψ` of `ℂ` and continuous `Γ : ℂ → ℂ` with `ψ ∘ F = Γ ∘ ψ` | same, for every `c` and `θ` |
| `invariant_interval_iff` | Theorem 6.1(3): for `c ≤ 1/4`, `g(I) ⊆ I` iff `s ≤ s*`, i.e. iff `c ≥ c_min` | stated in the coordinate `s ≥ 0`, `c = (1 − s²)/4`, which parametrises exactly the `c ≤ 1/4`; the reformulation "iff `c ≥ c_min`" is the monotone change of variable `s = √(1 − 4c)` and is not a separate compared statement |
| `vertex_orbit_bounded_iff` | Theorem 8.1: for `η₊, η₋ > 0` and real `c`, the orbit of `z_t = (η₋ − 1)/(2η₋)` under `g` is bounded iff `c ≤ 1/4`, `c_min ≤ c`, `1/η₋ − 2/η₊ ≤ √(1 − 4c)` | same |
| `orbit_zero_bounded_set_eq_iff` | Theorem 8.4(2): the set of real `c` with bounded orbit of `0` equals `[c_min, 1/4]` iff `η₋ = 1` and `η₊ ≤ 2` | same; set equality written as `∀ c, … ↔ c ∈ Set.Icc …` |
| `orbit_zero_least_parameter` | Theorem 8.5(1): the bounded set of the orbit of `0` lies in `[c₁, 1/4]` and its least element is `c₁`; Theorem 8.4(1): if `η₋ ≠ 1` then `c₁ < c_min` | conjunction of the two; the upper bound `1/4` is the separate fact Theorem 6.1(1), proved in the development and not compared here |

## Left out on purpose

- Theorem 3.1 (equal rates: affine conjugacy, the critical-start set is `1/4 + η⁻²(M − 1/4)`, area `A_M/η⁴`). It is
  formalized in the development (`EtaFractal.Symmetric`) but is an easy consequence of the classical conjugacy of the
  Mann map of `z² + c` with `w ↦ w² + C`. It is not offered as a research result.
- Lemma-level and routine results (local slope identities, escape for `c > 1/4`, stability thresholds, the
  dominance identities of Section 7, the OP2–OP5 lemmas). They stay in the development and are not compared.
- Everything the paper proves on paper, by certificate or numerically: the measure and Cantor statements of
  Theorem 8.5(2)–(5), non-closedness and disconnected closures (Section 11), `dim_H ∂P = 2` (Section 10), the
  complex-scale law of version 2. None of these is claimed by this package.

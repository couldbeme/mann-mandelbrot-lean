# A sign-switched Mann–Mandelbrot family: Lean 4 formalization

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-21-000064.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000064)

For `c ∈ ℂ` and two step sizes `η₊, η₋` consider

    F(z) = z + η(d)·d,   d = z² + c − z,   η(d) = η₊ if Re(e^{−iθ} d) ≥ 0, and η₋ otherwise,

and the parameter set `P` of the `c` for which the orbit of a fixed start `z₀` stays bounded. With one step size
this is the Mann iteration of `z² + c`, which is affinely conjugate to `w ↦ w² + C`. With two step sizes the map
jumps across the line where the rule switches. This repository holds a Lean 4 proof of the exact results of the
preprint

> A. Zhuravlyova, *A sign-switched Mann–Mandelbrot family*, Zenodo, 2026, doi:10.5281/zenodo.24477797,

and eight of them are stated in `Challenge.lean` for Comparator.

## What is proved

Theorem numbers are those of version 1 of the preprint. In Lean, `ep` is `η₊` and `em` is `η₋`.

1. **Exact homogeneity** (Theorem 4.2(1), `MannMandelbrot.homogeneity`). Let the switching rule depend on `d` only
   through its direction (true for every half-plane rule). Multiplying both rates by a real `k ≠ 0` and moving the
   start from `1/2 + w` to `1/2 + w/k` maps `P` onto its image under `c ↦ 1/4 + (c − 1/4)/k²`. Rates and `w` may be
   any complex numbers.
2. **Area law** (Theorem 4.2(3), `MannMandelbrot.area_scaling`). Under the same conditions the area of `P` is
   multiplied by `k⁻⁴`.
3. **Discontinuity** (Theorem 5.1(1), `MannMandelbrot.discontinuous_on_switching_line`). If `η₊ ≠ η₋`, `F` is
   discontinuous at every point of the switching line `Re(e^{−iθ} d) = 0` where `d ≠ 0`.
4. **No topological conjugacy** (Theorem 5.1(3), `MannMandelbrot.not_topologically_conjugate`). If `η₊ ≠ η₋`, then
   for every `c` and `θ` there is no homeomorphism `h` of the plane and continuous map `P` with `h ∘ F = P ∘ h`; in
   particular `F` is conjugate to no quadratic polynomial.
5. **Invariant interval** (Theorem 6.1(3), `MannMandelbrot.invariant_interval_iff`). On the real line with `θ = 0`,
   write `c = (1 − s²)/4`, `s ≥ 0`, with fixed points `x∓ = (1 ∓ s)/2`. For `η₊, η₋ > 0` the map sends
   `I = [x₋ − 1/η₊, x₊]` into itself exactly when `s ≤ s* = 1/η₋ + 2/√(η₊η₋)`, that is, when
   `c ≥ c_min = 1/4 − (s*)²/4`.
6. **The vertex orbit, exactly** (Theorem 8.1, `MannMandelbrot.vertex_orbit_bounded_iff`). The orbit of the vertex
   `(η₋ − 1)/(2η₋)` of the `η₋` branch is bounded exactly when `c ≤ 1/4`, `c ≥ c_min` and
   `1/η₋ − 2/η₊ ≤ √(1 − 4c)`. For `η₊ ≤ 2η₋` this is the interval `[c_min, 1/4]`.
7. **The orbit of 0, exactly** (Theorem 8.4(2), `MannMandelbrot.orbit_zero_bounded_set_eq_iff`). The set of real
   `c` with bounded orbit of `0` equals `[c_min, 1/4]` exactly when `η₋ = 1` and `η₊ ≤ 2`.
8. **The least bounded parameter** (Theorems 8.4(1) and 8.5(1), `MannMandelbrot.orbit_zero_least_parameter`). With
   `s₁ = (1 + √((1 − η₋)² + 4η₋/η₊))/η₋` and `c₁ = (1 − s₁²)/4`, the number `c₁` is the least real `c` with bounded
   orbit of `0`, and `c₁ < c_min` whenever `η₋ ≠ 1`. At `c₁` the orbit is `0, x₋ − 1/η₊, x₊, x₊, …`.

On the diagonal `η₊ = η₋` the vertex theorem (6) is the classical fact `M ∩ ℝ = [−2, 1/4]` carried over by the
affine conjugacy with `w ↦ w² + C`. Off the diagonal there is no such shortcut: by (4) the map is conjugate to no
continuous map at all.

[FIDELITY.md](FIDELITY.md) traces every definition and every compared theorem in `Challenge.lean` to the preprint.

## What is not claimed

The preprint also contains results proved on paper, results resting on interval-arithmetic certificates, and
numerical observations. Among them: for `η₋ ≤ 4η₊` the exceptional set of the orbit of `0` below `c_min` is nowhere
dense, null for almost every rate pair, and contains a Cantor set when `η₋ ≠ 1`; for the critical-type start `P` is
not closed on intervals of ratios `η₋/η₊`, and its closure is disconnected at thirteen ratios; the boundary of `P`
has Hausdorff dimension 2 for `η₋/η₊ ∈ [1/2, 4]`, by a computer-assisted proof that rests on a renormalization
theorem not checked by a human expert. None of these is formalized or claimed here. The homogeneity theorem is
proved for real `k` only.

## Files

| File | Content |
|---|---|
| `Challenge.lean` | the definitions and the eight statements, with `sorry`; imports only Mathlib |
| `Solution.lean` | the same eight statements, each proved from the development |
| `EtaFractal/` | the development: fourteen modules (`T1Symmetric` to `T4Dominance`, `OP1` to `OP5`) |
| `comparator.json` | the eight compared theorems and the permitted axioms |
| `Axioms.lean` | `#print axioms` for 125 theorems of the development and the eight compared theorems |
| `formalization.yaml` | metadata: provenance, sources, classification, production, review |
| `FIDELITY.md` | definition-by-definition and theorem-by-theorem comparison with the preprint |
| `SHA256SUMS` | SHA-256 of every Lean source, the Lake files and `comparator.json` (`shasum -a 256 -c SHA256SUMS`) |
| `scripts/` | Palomar's source check (`check-lean-sources.py`) and Comparator runner (`verify-comparator.sh`) |

The definitions in `Challenge.lean` carry the names and bodies of the development (`EtaFractal.BddOrbit`,
`EtaFractal.Asym.Fa`, `EtaFractal.OneD.g` and so on), so that Comparator can check that the statements in
`Challenge.lean` and `Solution.lean` mean the same thing.

## The two Zenodo records

The preprint (doi:10.5281/zenodo.24477797) and the Lean archive released with it (eta-fractal-lean,
doi:10.5281/zenodo.24477793) form one result: the preprint states and proves the theorems, the archive checks the
exact ones in Lean. This repository is a single Palomar submission for both. The Challenge states the preprint's
theorems and the Solution proves them with the archive's development, so neither record alone gives a
Challenge–Solution pair, and two submissions would register the same Lean proofs twice. The fourteen modules here
have the proof text of the archive unchanged; they differ only by the module-system header (`module`,
`public import`, `@[expose] public section`).

## Related work

For one step size the parameter set from the critical point of the Mann map is the Mandelbrot set scaled by `η⁻²`
about `1/4`; the "superior Mandelbrot sets" of Rani and Kumar (2004) and later work start the Mann orbit at `0`
instead. The nearest two-parameter family found in the literature is the `(K, θ)`-Mandelbrot set of Fletcher and
Goodman (Conform. Geom. Dyn. 14 (2010) 322–336), a non-holomorphic, direction-dependent escape-time set for a
degree-two map; their map is continuous and their set compact. Formal complex dynamics in Lean includes
G. Irving's `ray` (connectedness of the Mandelbrot set); Bai, Li, Yu and Liang (arXiv:2602.17064) formalize
Krasnosel'skii–Mann iterations of nonexpansive operators on Hilbert spaces. The preprint reports that the explicit
`c₁`, the vertex theorem and the criterion for the orbit of `0` were not found in the sources it read; novelty has
not been established beyond that search. The intended readers are people working on parameter spaces of quadratic
families (holomorphic and not), on real one-dimensional dynamics, and on discontinuous piecewise-smooth maps.

## How it was made

The results, the proofs and the Lean development were produced with substantial help from Anthropic's Claude
models, working through Claude Code under the direction of Alexandra Zhuravlyova, who is responsible for the
repository. Independent model instances read the Lean statements of the original development against the preprint.
No human specialist has reviewed the proofs or this formalization.

## Checking

With elan installed:

    lake exe cache get
    lake build
    lake env lean Axioms.lean
    ./scripts/verify-comparator.sh      # Linux, needs bubblewrap

`lake build` prints `sorry` warnings from `Challenge.lean` only. `Axioms.lean` prints one line per theorem, each
naming only `propext`, `Classical.choice` and `Quot.sound`. The last command runs the `lake comparator` of the
toolchain with the independent kernels NanoDa and con-ron, as Palomar does.

Versions: Lean 4.35.0 (`leanprover/lean4:v4.35.0`); Mathlib tag `v4.35.0`, commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, with the dependency pins in `lake-manifest.json`.

## Contact

Alexandra Zhuravlyova, alexa.zhuravl@gmail.com

## Licence

Apache-2.0; see [LICENSE](LICENSE).

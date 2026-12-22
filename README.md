# Atomic characterisation of weighted tent spaces with Whitney averages

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/whitney_tent_atomic_decomposition.pdf` by Dmitry Serikov.

## Setting

For `m > 0`, `β ∈ ℝ`, `0 < p < ∞` and `0 < q, r ≤ ∞` the space `T^{p,q,r}_β` consists of the measurable functions `f` on the
upper half-space `(0,∞) × ℝ^n`, `n ≥ 1`, for which the vertical functional

```
A f(x) = ( ∫_0^∞ ( t^{-β} W_r f(t,x) )^q dt )^{1/q}
```

belongs to `L^p(ℝ^n)`. Here `W_r f(t,x)` is the average in `L^r` of `|f|` over the Whitney region `(2^{-m}t, t) × B(x, t^{1/m})`,
with essential suprema if `q = ∞` or `r = ∞`. An `s`-atom is a function supported in the tent over a ball `B` with
`‖A a‖_{L^s} ≤ |B|^{1/s - 1/p}`.

## Results

* **Decomposition** (`atomic_decomposition`). If `0 < p < ∞`, `p ≤ q ≤ ∞` and `0 < r ≤ ∞`, every function in `T^{p,q,r}_β` is a sum
  `∑ λ_i a_i` of `∞`-atoms with `(∑ |λ_i|^p)^{1/p} ≤ C ‖f‖`. If `q < ∞` and `f ∈ T^{q,q,r}_β`, the series converges also there.
* **Characterisation** (`tentNorm_equiv_atomicNorm`, `memTent_iff_atomic`). If `p ≤ min(1,q,r)` and `p ≤ s ≤ ∞`, the quasi-norm is
  equivalent to the atomic quasi-norm defined by `s`-atoms.
* **Necessity** (`finiteSynthesis_iff`). Sums of `N` atoms have quasi-norm `O(N^{1/p})` if and only if `p ≤ min(1,q,r)`.
* **Extrapolation** (`extrapolation_from_atoms`, `extension_from_atoms`). If `p ≤ min(1,q,r)` and `q < ∞`, a linear operator which is bounded on
  `T^{q,q,r}_β` and uniformly bounded on `∞`-atoms extends to `T^{p,q,r}_β`, with a bound depending only on the bound on atoms. The
  boundedness on `T^{q,q,r}_β` is a hypothesis of the theorem.
* **Auxiliary results.** Change of aperture for `p ≤ q` (`aperture_change`) and the equivalence with a discrete quasi-norm
  (`tentNorm_equiv_dyadic`).

## Relation to earlier work

P. Auscher, H. Hou, E. Lorist and A. Rosén (arXiv:2609.29712) remarked that the atomic decomposition of these spaces was not known to
them for `p ≤ 1` except when `q = r ≥ p`. The case `q = r` is classical (Coifman, Meyer and Stein; Russ; Amenta).

For `p ≤ 1` and `p ≤ q` the decomposition can also be derived from known results: the discrete characterisation of the spaces (L. Haardt,
arXiv:2602.20305, and arXiv:2609.29712) and the atomic decomposition of Triebel–Lizorkin sequence spaces by Frazier and Jawerth.
We have not found this consequence in the literature. The paper gives a direct proof with atoms defined by the
continuous functional, and shows that the conditions for the characterisation are necessary. References are given in the paper.

## Scope

All theorems, propositions, lemmas and corollaries of the paper are formalised, without hypotheses taken from the literature. The
remarks of the paper are not formalised. The cases `q < p` and `p = ∞`, the duality theory, and the conjecture on the Lions operators
`R^A_{1/2}, R^A_0` discussed in arXiv:2609.29712 are not treated.

## Modules

| Module | Content |
|---|---|
| `PowerNorms` | quasi-norms of nonnegative functions |
| `DyadicGeometry` | dyadic cubes, Whitney boxes, averages |
| `Stopping` | maximal cubes, stopping classes, the packing estimate |
| `Aperture` | change of aperture for sequences |
| `TentSpaces` | Whitney averages, the vertical functional, the quasi-norm |
| `Comparison` | comparison with the discrete functional |
| `Atoms` | tents, atoms, synthesis |
| `Decomposition` | the atomic decomposition |
| `Characterisation` | the equivalence of quasi-norms |
| `Necessity` | the examples for the necessity of the conditions |
| `Extrapolation` | extrapolation and extension from atoms |

## Build

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

`python3 scripts/declaration_inventory.py` compares, by name, the declarations of the compiled environment (listed by
`scripts/EnvironmentInventory.lean`) with `AxiomAudit.lean` and with the names annotated in the paper.

`python3 scripts/verify_whitney_tent_atomic_decomposition.py` needs numpy. It tests the construction and the examples in floating-point
arithmetic for `n = m = 1` and writes `scripts/whitney_tent_atomic_decomposition_verification.json`.

## License

Apache-2.0.

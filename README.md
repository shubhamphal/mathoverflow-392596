# Uniform Bounds and Exact Extremal Theory for Equal-Diameter Triangulations of Convex Polygons (MathOverflow 392596)

Self-contained Lean 4 formalization and companion 15-page AMS paper resolving [MathOverflow question 392596](https://mathoverflow.net/questions/392596) (*"Cutting convex polygons into triangles of same diameter"*, posed by `Nandakumar R` on May 12, 2021; edited May 18, 2021).

## Main Results

For a strictly convex `n`-gon `P` (`n >= 3`) in the Euclidean plane `Plane = EuclideanSpace R (Fin 2)`, let `m_min(P)` (`minEquidiameterTriangles P`) be the least number of non-degenerate closed triangles with pairwise disjoint interiors, union `P`, and a common positive Euclidean diameter (allowing arbitrary Steiner points and T-junctions), and let `f(n) = sup_P m_min(P)` (`minimaxEquidiameterTriangles n`). In [`Mathoverflow392596.lean`](Mathoverflow392596.lean) (8,547 lines, 4 selective Mathlib imports, zero `sorry`, zero custom axioms, zero computational reflection), we prove:

| Result | Lean 4 declaration (`Mathoverflow392596.*`) | Line |
|---|---|---:|
| Exact triangle spectrum `0 < r <= diam(T)` | `triangle_equidiameter_spectrum` | `#L8347` |
| Convex `n`-gon continuum spectrum `(0, r_0]` | `convex_ngon_equidiameter_spectrum` | `#L8364` |
| Thin-slab linear bound `m <= 64 n` (width `<= diam(P) / (10 n)`) | `thin_convex_ngon_linear_upper_bound` | `#L8392` |
| Uniform shape-independent bound `m <= 704 n^3` (`n >= 3`) | `convex_ngon_equidiameter_upper_bound` | `#L8403` |
| Affirmative resolution of MathOverflow 392596 | `mathoverflow_392596` | `#L8411` |
| Sharp universal non-conforming lower bound `m >= n - 2` | `convex_ngon_min_lower_bound_and_sharp` | `#L8421` |
| Exact characterization of `2`-triangle convex quadrilaterals | `convex_quadrilateral_two_iff` | `#L8430` |
| `2 <= m_min(P) <= 4` and refutation of Note 1 on `Q_4 = conv{(0,0),(8,0),(7,3),(6,5)}` | `convex_quadrilateral_classification_and_note1_refutation` | `#L8451` |
| Exact minimax numbers `f(3) = 1` and `f(4) = 4` | `minimaxEquidiameterTriangles_three_and_four` | `#L8479` |
| Two-sided minimax bounds `2n - 5 <= f(n) <= 704 n^3` (`n >= 5`) | `minimaxEquidiameterTriangles_bounds` | `#L8515` |
| Forced diameter collapse `r < (4 / (n - 1)) diam(P)` (`n >= 6`) | `convex_ngon_diameter_collapse` | `#L8530` |
| Existence and unboundedness on non-convex simple quadrilaterals | `nonconvex_simple_quadrilateral_unbounded` | `#L8540` |

## Repository Structure

- `Mathoverflow392596.lean` -- complete self-contained Lean 4 proof (8,547 lines).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- pure-Mathlib challenge specification (122 lines) and comparator configuration verifying all 12 exported theorems against `[propext, Classical.choice, Quot.sound]`.
- `paper/mathoverflow_392596.tex`, `paper/mathoverflow_392596.pdf` -- self-contained 15-page AMS paper.
- `formalization.yaml` -- schema v0.4 formalization metadata and theorem alignment.

## Building and Verification

Requires Lean `v4.35.0-rc2` (matching Mathlib `v4.35.0-rc2`):

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```

## Authors and License

- **Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
- **License:** Apache-2.0 (see [`LICENSE`](LICENSE))

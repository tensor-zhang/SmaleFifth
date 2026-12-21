# Smale’s fifth problem in Lean 4

This repository formalizes **Theorem B**, the uniform height bound in Liang Zhang and Xiaohua (Michael) Xuan’s [*Smale’s Fifth Problem: A Complete Solution and an Explicit Decision Algorithm*, version 3](https://hexagonmath.org/pdf/2612.01954v3).

The Lean declaration is [`SmaleB.Paper.theoremB`](SmaleB/Paper/Main.lean). Its [statement](SmaleB/Paper/Statement.lean) and the [proof](SmaleB/Paper/Main.lean) are available through `import SmaleB`.

| Result | Scope | Status |
| --- | --- | --- |
| Theorem B | Uniform height bound for rational points in genus at least two | Formalized in v0.1.0 |
| Theorem 10.1 | Search for integral points in genus zero and one | Planned |
| Theorem A | Decision bound for integral zeros of bivariate integer polynomials | Planned |

## The statement

There is a single real number $A>0$ with the following property. Let $F\in\mathbb Z[X,Y]$ be absolutely irreducible, and let $C$ be the normalization of its projective closure over $\overline{\mathbb Q}$. If $g(C)\ge 2$, then every $(x,y)\in\mathbb Q^2$ with $F(x,y)=0$ satisfies

$$
\max\{h(x),h(y)\}\le (2+s(F))^A.
$$

Here $s(F)$ is the dense input length in equation (1.1). For a reduced fraction $a/b$, its height is $h(a/b)=\log\max\{|a|,|b|\}$. The exponent is independent of the degree, coefficients, genus and point. The bound includes singular affine points.

The [normalization](SmaleB/Paper/Normalization.lean) is constructed from the projective closure. The [genus](SmaleB/Paper/Cohomology.lean) is the dimension of $H^1(C,\mathcal O_C)$ over $\overline{\mathbb Q}$. The proof relates this dimension to regular differentials in [Geometry.lean](SmaleB/Paper/Geometry.lean).

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. Run these commands from the repository root. The [toolchain](lean-toolchain) selects Lean 4.34.1. The [Lake manifest](lake-manifest.json) pins mathlib and its dependencies.

```sh
lake exe cache get
lake --wfail build
```

The first command fetches the mathlib build cache. The second builds the project and treats warnings as failures. After the initial setup, rerun the second command to check local changes.

Inspect the proposition and the axioms used by its proof directly in Lean.

```sh
lake env lean --stdin <<'LEAN'
import SmaleB
#print SmaleB.Paper.PaperTheoremB
#check SmaleB.Paper.theoremB
#print axioms SmaleB.Paper.theoremB
LEAN
```

The theorem has type `SmaleB.Paper.PaperTheoremB`. The axiom report should list exactly Lean’s three standard principles `propext`, `Classical.choice` and `Quot.sound`. A proof that used an unfinished declaration would also list `sorryAx`.

## Guide to the proof

The proof follows the contradiction argument in §§2–9. The order of choices matters. The integer matrices and auxiliary labels are fixed before the certificate prime varies.

| Paper | Lean sources | Role |
| --- | --- | --- |
| §2 | [Obstruction](SmaleB/Paper/Obstruction.lean), [Parameters](SmaleB/Parameters.lean) | Prove the length-two Witt obstruction with a height threshold whose logarithm is linear in $n$ for fixed $B$. |
| §§3–5 | [Geometry](SmaleB/Paper/Geometry.lean), [Witt](SmaleB/Paper/Witt.lean) | Construct the tricanonical model, lift a section and obtain controlled local identities. |
| §§6–7 | [SixErrors](SmaleB/SixErrors.lean), [Amplification](SmaleB/Paper/Amplification.lean), [Rows](SmaleB/Paper/Rows.lean) | Separate the six errors and bound the Taylor matrices. |
| §§8–9 | [Grid](SmaleB/Paper/Grid.lean), [LocalLift](SmaleB/Paper/LocalLift.lean), [Certificate](SmaleB/Paper/Certificate.lean) | Choose the parameters, construct common lifts and produce the polynomial certificate. |
| Theorem B | [Main](SmaleB/Paper/Main.lean) | Combine the four conditions of Proposition 2.2 to obtain the contradiction. |

Some local arguments differ from the paper. For example, §3 uses resultants to bound the required finite series truncations, and the successive lifts in §4 use a coarser estimate for the normal layers.

## Dependencies and attribution

- [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) is a Git dependency managed by Lake.
- [OAI/](OAI/) contains 247 unmodified Lean modules from [OpenAI’s mathematics repository at `d8a83e95`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI). These are the transitive imports of [Cost.Switch](OAI/NumberTheory/ABC/Cost/Switch.lean) and [HeightPrice.Close](OAI/NumberTheory/ABC/HeightPrice/Close.lean), including those two modules. The upstream license is reproduced in [LICENSE-OpenAI](LICENSE-OpenAI).
- [PriceInput](SmaleB/PriceInput.lean), [PriceComparison](SmaleB/PriceComparison.lean) and [PriceBounds](SmaleB/PriceBounds.lean) adapt and extend these results to obtain simultaneous local comparisons and the height obstruction for a common price.

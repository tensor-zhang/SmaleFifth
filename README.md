# Smale’s fifth problem in Lean 4

This repository formalizes the three main theorems of Liang Zhang and Xiaohua (Michael) Xuan’s [*Smale’s Fifth Problem: A Complete Solution and an Explicit Decision Algorithm*, version 3](https://hexagonmath.org/pdf/2612.01954v3). A single `import SmaleB` provides all three proofs.

| Result | Statement | Lean proof |
| --- | --- | --- |
| Theorem A | [A single-exponential decision algorithm for integral zeros](SmaleB/Decision/Statement.lean) | [`SmaleB.Paper.Decision.theoremA`](SmaleB/DecisionWork.lean#L22) |
| Theorem 10.1 | [A test complete in genus zero and one](SmaleB/Decision/Statement.lean) | [`SmaleB.Paper.Decision.theorem10_1`](SmaleB/DecisionWork.lean#L17) |
| Theorem B | [A uniform height bound in genus at least two](SmaleB/Paper/Statement.lean) | [`SmaleB.Paper.theoremB`](SmaleB/Paper/Main.lean#L69) |

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. From the repository root, fetch the mathlib cache and build the project with warnings treated as errors.

```sh
lake exe cache get
lake --wfail build
```

The [toolchain](lean-toolchain) selects Lean 4.34.1. The [manifest](lake-manifest.json) pins mathlib and its dependencies. To inspect the types and the axioms used by the proofs, run the following after the build.

```sh
lake env lean --stdin <<'LEAN'
import SmaleB
#check SmaleB.Paper.Decision.theoremA
#check SmaleB.Paper.Decision.theorem10_1
#check SmaleB.Paper.theoremB
#print axioms SmaleB.Paper.Decision.theoremA
#print axioms SmaleB.Paper.Decision.theorem10_1
#print axioms SmaleB.Paper.theoremB
LEAN
```

Each axiom report should list only `propext`, `Classical.choice` and `Quot.sound`. The files contain proofs of existence and time bounds. The repository does not provide a command-line solver.

## Statements

Let $s(F)$ denote the dense input length from equation (1.1) of the paper.

### Theorem A

There are a deterministic machine and positive integers $c,K$ such that for every $F\in\mathbb Z[X,Y]$ the machine decides whether $F$ has an integral zero in at most $K\,2^{s(F)^c}$ steps. This includes reducible and constant polynomials.

### Theorem 10.1

One deterministic machine halts on every encoded polynomial in at most $2^{(s(F)+2)^k}$ steps for a fixed natural number $k$. Every yes answer guarantees an integral zero. If $F$ is absolutely irreducible and its normalized projective curve has genus zero or one, the machine accepts whenever an integral zero exists.

Both theorems use [mathlib’s TM2 model with finite stack alphabets](SmaleB/Decision/Statement.lean). The output is one bit. The [encoding](SmaleB/Decision/Encoding.lean) has length $\deg F+1+2s(F)\leq 3s(F)$. [TimeModel.lean](SmaleB/Decision/TimeModel.lean) proves equivalence with direct machine formulations, including the version of Theorem A with positive real constants.

### Theorem B

There is a single real number $A>0$ with the following property. Let $F\in\mathbb Z[X,Y]$ be absolutely irreducible, and let $C$ be the normalization of its projective closure over $\overline{\mathbb Q}$. If $g(C)\ge 2$, then every $(x,y)\in\mathbb Q^2$ with $F(x,y)=0$ satisfies

$$
\max\{h(x),h(y)\}\le (2+s(F))^A.
$$

For a reduced fraction $a/b$, its height is $h(a/b)=\log\max\{|a|,|b|\}$. The exponent is independent of the degree, coefficients, genus and point. The bound includes singular affine points.

The [normalization](SmaleB/Paper/Normalization.lean) is constructed from the projective closure. The [genus](SmaleB/Paper/Cohomology.lean) is the dimension of $H^1(C,\mathcal O_C)$ over $\overline{\mathbb Q}$. The proof relates this dimension to regular differentials in [Geometry.lean](SmaleB/Paper/Geometry.lean).

## Guide to the proof

### Theorems A and 10.1

[DecisionWork.lean](SmaleB/DecisionWork.lean) assembles the proofs. The algorithm combines bounded search with a low-genus test on factors. It does not need to determine the genus of the input.

| Paper | Lean sources | Role |
| --- | --- | --- |
| §§10.1–10.2 | [GenusZero](SmaleB/DecisionWork/GenusZero.lean), [Thue](SmaleB/Decision/Thue.lean), [HeightTools](SmaleB/Decision/HeightTools.lean) | Reduce to bounded searches using parametrizations, resultants, height estimates and continued fractions. |
| §§10.3–10.4 | [GenusOne](SmaleB/DecisionWork/GenusOne.lean), [Cubic](SmaleB/Decision/Cubic.lean) | Construct cubic models, bound the candidate lists and recover integral preimages. |
| §10 | [LowGenus](SmaleB/Decision/LowGenus.lean), [Singular](SmaleB/Decision/Singular.lean) | Combine the smooth cases with the linear and singular cases. |
| §11 | [Algorithm1](SmaleB/Decision/Algorithm1.lean), [Height](SmaleB/Decision/Height.lean), [Main](SmaleB/Decision/Main.lean) | Use Theorem B for the high-genus bound and prove that the two searches decide existence. |
| §§10–11 | [Cost](SmaleB/DecisionWork/Cost.lean), [Bridge](SmaleB/Complexity/Bridge.lean) | Prove the running times for both searches, factorization and Algorithm 1 in the machine model. |

For the genus-one resultants, Lean recovers integer roots using signs of forward differences, binary search and direct verification. In §11, `pAlgSplit` shows that a single bounded search on the original input gives the same answer as the bounded searches on all factors. The low-genus test still runs on individual factors.

### Theorem B

The proof follows the contradiction argument in §§2–9. The order of choices matters. The integer matrices and auxiliary labels are fixed before the certificate prime varies.

| Paper | Lean sources | Role |
| --- | --- | --- |
| §2 | [Obstruction](SmaleB/Paper/Obstruction.lean), [Parameters](SmaleB/Parameters.lean) | Prove the length-two Witt obstruction with a height threshold whose logarithm is linear in $n$ for fixed $B$. |
| §§3–5 | [Geometry](SmaleB/Paper/Geometry.lean), [Witt](SmaleB/Paper/Witt.lean) | Construct the tricanonical model, lift a section and obtain controlled local identities. |
| §§6–7 | [SixErrors](SmaleB/SixErrors.lean), [Amplification](SmaleB/Paper/Amplification.lean), [Rows](SmaleB/Paper/Rows.lean) | Separate the six errors and bound the Taylor matrices. |
| §§8–9 | [Grid](SmaleB/Paper/Grid.lean), [LocalLift](SmaleB/Paper/LocalLift.lean), [Certificate](SmaleB/Paper/Certificate.lean) | Choose the parameters, construct common lifts and produce the polynomial certificate. |
| Theorem B | [Main](SmaleB/Paper/Main.lean#L69) | Combine the four conditions of Proposition 2.2 to obtain the contradiction. |

Some local arguments differ from the paper. For example, §3 uses resultants to bound the required finite series truncations, and the successive lifts in §4 use a coarser estimate for the normal layers.

## Dependencies and attribution

- [mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) is a Git dependency managed by Lake.
- [OAI/](OAI/) contains 247 unmodified Lean modules from [OpenAI’s mathematics repository at `d8a83e95`](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI). These are the transitive imports of [Cost.Switch](OAI/NumberTheory/ABC/Cost/Switch.lean) and [HeightPrice.Close](OAI/NumberTheory/ABC/HeightPrice/Close.lean), including those two modules. The upstream license is reproduced in [LICENSE-OpenAI](LICENSE-OpenAI).
- [PriceInput](SmaleB/PriceInput.lean), [PriceComparison](SmaleB/PriceComparison.lean) and [PriceBounds](SmaleB/PriceBounds.lean) adapt and extend these results to obtain simultaneous local comparisons and the height obstruction for a common price.
- [Machine library](SmaleB/Complexity/Vendor/README.md) contains 34 adapted Lean modules from Anthropic’s formalization of the Exponential Time Hypothesis. They supply timed programs and the compiler to TM2. The [license](SmaleB/Complexity/Vendor/LICENSE) and original notices are included.

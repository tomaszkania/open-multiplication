# Open multiplication in group algebras and C⋆-algebras

This Lean 4 project formalises the main results of the paper by Antonio Acuaviva,
Felipe I. Flores, Tomasz Kania and Natalia Maślany. It includes the full lower
bound in [Theorem A](#theorem-a) and the three parts of [Theorem E](#theorem-e).
See [Main results](#main-results) for the correspondence with Theorems A–G
and [Scope of the checks](#scope-of-the-checks) for the limits of the formalisation.

## Reproducing the checks

Install Git and [elan](https://github.com/leanprover/elan). From the repository
root, run these commands in a Unix-like shell. The first run needs network access.

```sh
sh scripts/cache.sh
sh check.sh
REPLAY_JOBS=2 sh replay.sh
```

The project pins Lean **4.36.0** and Mathlib **v4.36.0** at commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The cache script fetches compiled
dependencies for the Mathlib imports used here. The [GitHub Actions workflow](.github/workflows/lean.yml)
runs these checks on pushes, pull requests and manual requests.

- [check.sh](check.sh) builds the project with warnings treated as errors,
  runs [Examples.lean](Examples.lean) and compares the inspection reports
  with the copies in the repository. After an intentional change, use
  `sh check.sh --refresh` and review the resulting diff.
- [Statements.txt](Statements.txt) contains the definitions and theorem types
  printed by [Statements.lean](Statements.lean). To use them in Lean, add
  `import OpenMultiplication` to a file in this project.
- [Audit.lean](Audit.lean) checks that the root imports every proof module.
  It examines the transitive axiom dependencies of all 834 declarations
  in 57 project modules, including the root. Only `propext`,
  `Classical.choice` and `Quot.sound` are allowed. [Axioms.txt](Axioms.txt)
  also lists the dependencies of 55 named results.
- [replay.sh](replay.sh) runs Lean’s kernel checker in a separate process
  for each of the 56 proof modules. The root file contains only imports
  and documentation. Omit `REPLAY_JOBS=2` for sequential replay.

## Main results

Names in the table are relative to the namespace `OpenMultiplication`.
Source links point to the files containing the public statements.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| [A](OpenMultiplication/TheoremA.lean) | `GroupL1.theoremA_quantitative`, `GroupL1.obstruction`, `GroupL1.theoremA` | Full lower bound with a threshold uniform in the group, element and phase, a zero-product witness and failure of openness |
| [B](OpenMultiplication/Convolution.lean) | `GroupL1.theoremB` | Failure of openness for every non-Abelian discrete group |
| [C](OpenMultiplication/TheoremC.lean) | `theoremC`, `theoremC_best` | Commutativity, closed Gelfand embedding, separation, the two norm inequalities and optimality of the universal coefficient 1/4 |
| [D](OpenMultiplication/Convolution.lean) | `GroupL1.theoremD` | Uniform openness exactly for finite Abelian groups |
| [E](OpenMultiplication/TheoremE.lean) | `theoremE`, `theoremEi`, `theoremEii`, `theoremEiii` | Reversibility, the unital classification and the optimal product of radii for stable algebras |
| [F](OpenMultiplication/Radical.lean) | `theoremF` | Maximal left ideals have codimension one, commutators belong to the Jacobson radical and semisimplicity forces commutativity |
| [G](OpenMultiplication/TheoremG.lean) | `theoremG` | The character-kernel dichotomy, closed and stabilising powers in the second case, the truncated-polynomial quotient and the commutator inclusion in both cases |

### Definitions and models

[Defs.lean](OpenMultiplication/Defs.lean) defines `Factors a b c r s` by
the existence of factors of `c` in the open balls about `a` and `b` with
radii `r` and `s`. The equivalence of `OpenMul` with Mathlib's
`IsOpenMap` for multiplication is proved in
[Topology.lean](OpenMultiplication/Topology.lean). `UniformMul` makes the
output radius independent of both centres. `SharpMul` asserts the exact
open-ball inclusion with output radius `r * s`. The unital Banach algebra
results use the manuscript's normalisation `‖1‖ = 1`.

[Convolution.lean](OpenMultiplication/Convolution.lean) realises
`GroupL1 G` as the commutant of the right translations on the full complex
ℓ¹ space. `GroupL1.coeff` is a surjective linear isometry onto that space.
`GroupL1.coeff_mul` identifies multiplication with discrete convolution.
The Wiener functions in A are given by absolutely summable coefficients on
ℤ. Their symbols are continuous functions on the circle. No countability
hypothesis on the underlying group is required.

### Theorem A

Fix Wiener functions $u,v$ and a number $\alpha>0$. There is a single
$K=K(u,v,\alpha)$ for every discrete group $G$, every $t$ of infinite
order in the Abelianisation, and every $c$ with $|c|=\alpha$. If
$|k|\ge K$ and $A*B=c\delta_{t^k}$, then

$$
\max\{\lVert A-u_t\rVert_1,\lVert B-v_t\rVert_1\}
\ge \min\{\lVert u\rVert_\infty,\lVert v\rVert_\infty\}.
$$

The example in [Examples.lean](Examples.lean) checks this precise order
of quantifiers. The general proof gives no explicit value of $K$.

1. [Push.lean](OpenMultiplication/Push.lean) constructs the contractive
   push-forward to the additive rationals taking $t$ to $1$. Thus a
   threshold proved for this one group works for every admissible pair.
2. [TheoremA.lean](OpenMultiplication/TheoremA.lean) and
   [Transport.lean](OpenMultiplication/Transport.lean) allow the phases
   to vary along a sequence. Compactness keeps the ultralimit on the same
   circle. Distances can reach the closed radius in the limit.
3. [Endpoint.lean](OpenMultiplication/Endpoint.lean) and
   [Transverse.lean](OpenMultiplication/Transverse.lean) bound both
   truncated factors away from zero by more than the truncation tolerance.
   [Torus.lean](OpenMultiplication/Torus.lean) proves that the straight-line
   homotopies avoid zero and uses continuous logarithms on circle slices
   to obtain the winding obstruction.
4. [Consequences.lean](OpenMultiplication/Consequences.lean) proves failure of
   openness at every non-trivial Wiener zero-product pair.
   [Constant.lean](OpenMultiplication/Constant.lean) proves the estimate for
   $u=v=1$ with $K=1$ as in Remark A.2.

#### Correction to the appendix

The source version checked here has SHA-256 digest
`e3f44f50ec2046c635f491af83dc295cd947ea93d72626615bf3a38fb8dc58de`.
The alternative proof uses a strict inequality although $r$ now equals
the minimum. In Lemma A.1 one can allow equality. Along the segment from
the non-zero constant to the transform, every parameter $s<1$ stays in
the open disc. At $s=1$ invertibility ensures non-vanishing.
`hasContinuousLog_of_closed_disc` verifies this analytic step.

The [optional patch](docs/appendix-endpoint.patch) updates the lemma,
its application and Remark A.2. To apply it, save the original source as
`Open_multiplication.tex` and run the following command from its directory,
adjusting the path to the checkout. The Lean build is independent of the TeX file.

```sh
git apply /path/to/open-multiplication/docs/appendix-endpoint.patch
```

### Theorem E

- **E(i)**. [Reversible.lean](OpenMultiplication/Reversible.lean) uses
  positive and negative parts of self-adjoint elements. Iterative halving
  of a commutator estimate gives centrality.
- **E(ii)**. [Classification.lean](OpenMultiplication/Classification.lean)
  expresses dimension at most one by the circle-extension criterion
  `DimLEOne X`. Every continuous map from a closed subset into the unit
  circle extends over the whole space. The space in `HasDimOneModel` is
  compact Hausdorff. Both implications are proved, including the explicit
  sufficient radius ε²/100 for continuous functions in
  [Functions.lean](OpenMultiplication/Functions.lean). The equivalence of
  this dimension criterion with the open-cover definition of covering
  dimension is outside the formalisation.
- **E(iii)**. [Stable.lean](OpenMultiplication/Stable.lean) uses the concrete
  finite-matrix description of stabilisation. A `MatrixCompletion D A`
  supplies isometric entry maps from D to A, the adjoint and matrix-unit
  multiplication identities, and density of their finite sums.
  `MatrixStable A` means that A itself admits such a system with D equal
  to A. The proof gives the radius rs for every such completion and proves
  optimality in every non-zero case. The identification with a separately
  constructed minimal C⋆-tensor product is outside the formalisation.
  The proofs `sharpMul_compacts` and `uniformMul_compacts` apply directly
  to compact operators on any infinite-dimensional complex Hilbert space,
  including non-separable spaces. They require no matrix completion as an
  additional hypothesis.

## Further results and proof choices

| Paper | Where to look |
| --- | --- |
| Corollary 1.1 and Theorem A | [Consequences.lean](OpenMultiplication/Consequences.lean) proves `GroupL1.torsion_abelian`, `GroupL1.integers_not_open` and `GroupL1.every_zero_pair`, including Fourier uniqueness on the relevant cyclic subgroup. |
| Proposition 2.1 | [Prelim.lean](OpenMultiplication/Prelim.lean) proves the local result under direct finiteness and the conclusions from openness at zero-product pairs. |
| Lemma 3.1 and Proposition 3.3 | [Asymmetric.lean](OpenMultiplication/Asymmetric.lean) constructs the asymmetric zero-product obstruction and proves `GroupL1.reversible_iff`. [Matrix.lean](OpenMultiplication/Matrix.lean) proves `MatrixObstruction.proposition33`, the quantitative bound for an irreducible unitary representation of dimension at least two. |
| Corollary 4.2 | [Operators.lean](OpenMultiplication/Operators.lean) proves the extension counterexample, including exactness, as well as non-openness for bounded operators and for the unitisation of the compacts. |
| Lemma 5.1 | [Module.lean](OpenMultiplication/Module.lean) and [Radical.lean](OpenMultiplication/Radical.lean) treat a cyclic representation and the quotient by a closed left ideal. |
| Lemma 6.1 and Corollaries 6.2–6.3 | [FiniteClassification.lean](OpenMultiplication/FiniteClassification.lean) proves both directions of the finite-dimensional classification and the equivalent single-generator criterion. [Small.lean](OpenMultiplication/Small.lean) covers a finite-dimensional commutator span or radical. |
| Propositions 7.1–7.2 | [Engel.lean](OpenMultiplication/Engel.lean) proves quasinilpotence of each inner derivation. [Residual.lean](OpenMultiplication/Residual.lean) and [CK.lean](OpenMultiplication/CK.lean) treat the closed radical powers and the C(K) application, including zero product determination for C(K). |

The proofs follow the mathematical statements, with some changes of argument.
For B, the main proof uses F, and the asymmetric pair is proved separately.
For D the infinite-group estimate uses Rudin–Shapiro
recursion. For G, estimates on finite coefficient systems replace the
complex-analytic argument. The finite-dimensional converse uses compactness
of bounded sequences of polynomial roots.

### Scope of the checks

The proof of A uses the constant-group, sequence-indexed instance of the
coefficient transfer in Lemma 2.2. The general surjection for ultraproducts of
varying semigroups is not treated. The cosine construction gives the required
zero product and character values without computing the full table of Fourier
coefficients in Lemma 2.3. The cited direct-finiteness theorem for group algebras,
the bidual identification with either Arens product in Corollary 4.2, and the
Čech cohomology argument in the appendix are outside the formalisation.

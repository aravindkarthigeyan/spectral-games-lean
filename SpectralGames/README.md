# Exact thresholds from approximate fixed points

Lean 4.34.1 · 24 December 2026

## What is proved

This project checks the two mathematical reductions in *Exact thresholds from approximate fixed points*. Its main outputs are two theorems in [Results.lean](Spectral/Results.lean). Start with their printed statements in [the audit](reports/rebuild.txt).

- **Spectral.entropy_decode** handles finite independent row menus for two compatible nonnegative matrices. The data are real-valued with explicit integer encodings and positive scaling denominators. For a positive encoded threshold, it proves that the existence of one first policy beating every opposing policy strictly in spectral radius is equivalent to a Boolean integer comparison on a valid dyadic fixed-point answer. The target uses Mathlib's actual complex spectral radius. The equality case belongs to the negative side of the strict test.
- **Spectral.Branch.Game.branching_decode** takes a turn-based game with finite action and outcome menus, positive integer masses summing to a common denominator, and natural offspring counts. For any initial type, one static extinction policy works against every static opposing policy exactly when the integer decoder returns true. Extinction here means that the finite-generation survival probabilities tend to zero. The same query answer works for every starting type.

Both theorems accept any answer satisfying a residual inequality. No input assumption states that the decoder is correct, that the policies have a prescribed winner, or that a suitable eigenvector is provided.

## The central branching result

[Spectral.Branch.Law.extinction_iff_below](Spectral/BranchGlobal.lean) handles arbitrary finite support graphs, including reducible matrices, zero rows and critical blocks. Let M be the mean offspring matrix, D a positive common denominator for its entries, U an integer bound on the absolute scaled entries, and n at least the number of types. Define

$$
K=8n!(D+U+1)^n,\qquad \eta=1/(DK).
$$

Replace row m by $(1-\eta)m+\eta k$ for one supported offspring vector k at that type. The theorem proves that survival from i is zero if and only if **some selection** makes the spectral radius of the perturbed matrix restricted to the types reachable from i strictly less than one.

The proof handles criticality in three steps.

1. A nonnegative matrix has a nonnegative Perron vector. On an irreducible block the vector is strictly positive. The transpose supplies the left witness. These facts are proved inside the project.
2. In a critical block, choose an outcome minimizing the weighted number of internal children. If no row gives a strict decrease, every outcome preserves Perron weight. Types of minimum weight then form a closed class, forcing every outcome to have exactly one internal child. This is precisely the immortal case.
3. A determinant gap protects supercritical blocks. The proof glues the selectors chosen on individual components and proves the equivalence with a single test of the reachable submatrix.

[Examples.lean](Examples.lean) verifies that one certain child and equally likely zero or two children have identical mean matrices. Their survival limits are one and zero, respectively. Their perturbed tests give opposite answers.

## How the shared solver interface works

The normalized map acts on the cube $[-1,1]^n$. The proof uses natural logarithms, a larger integer clipping bound, and a smaller tolerance than the paper sketch. The larger bound ensures that the decoder needs only integer arithmetic.

For a nonnegative, monotone, positively homogeneous row operator F, the central operation in logarithmic coordinates is

$$
y \longmapsto \min(C,\log\max(1,F(\exp y)/\lambda)).
$$

Coordinates are shifted and scaled between the logarithmic box and the unit cube. For the scaled integer threshold s and entry bound U, choose b with $s+U+1\le 2^b$. The explicit polynomial parameters are

$$
a=3+n^2+bn,\quad H=1+a(n+1),\quad C=H+n(b+1)+2,\quad k=2+a+b+C.
$$

The solver contract is a dyadic vector z in the cube with maximum residual at most $2^{-k}$. The output test uses $C(z_i+1)<2H$ on the specified starting set. The code clears the dyadic denominators. In particular, varying output precision across coordinates is allowed.

- [Unit.lean](Spectral/Unit.lean) proves the map is a nonexpansive self-map, the precision bound, the integer test and the existence of an answer with k+1 bits after the binary point. The existence argument uses real fixed points and rounding.
- [Precision.lean](Spectral/Precision.lean) shows that absolute errors at most $2^{-(m+4)}$ in the inner exponential and logarithm approximations suffice for an m-bit oracle answer, provided F is evaluated exactly at the approximate input. This includes nearest-grid rounding and projection back to the cube.
- [BranchGame.lean](Spectral/BranchGame.lean) and [Results.lean](Spectral/Results.lean) check the integer row transformation and a polynomial bound on the new bit parameters for branching games.

## Boundaries of the verification

The Lean project proves correctness of the reductions and the precision estimates. A full machine-checked P-membership theorem would also need the following ingredients.

1. A costed implementation of the approximate fixed-point solver. The relevant external result is [OpenAI, *Strongly polynomial linear programming*, Theorem 8](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf). The Lean project imports Mathlib only. It does not postulate that theorem as an axiom. It proves what is required of a solver answer and that such an answer exists.
2. A machine model and time bounds for reading and scaling the game, the dyadic exponential and logarithm routines, evaluation of the finite menus, and the integer decoder. The project does not implement a polynomial-time search for a valid query answer. Its error bounds concern mathematical values.
3. The game-theoretic identifications with unrestricted histories. [Asarin et al.](https://arxiv.org/abs/1506.04885) give the independent-row game interpretation. [Etessami and Yannakakis](https://homepages.inf.ed.ac.uk/kousha/j_sub_rmdp_rssg.pdf), especially Theorems 4.2 and 9.2, give static optimality and the equivalence to single-exit recursive stochastic games. The project works directly with the static quantifiers. It proves convergence of a generating-function recurrence and least-fixed-point duality, without constructing a probability space of infinite plays.

The results do not cover arbitrary coordinated matrix choices, multi-exit recursive games, or general extinction probability thresholds. Formal verification says nothing about priority.

## Reproduction

Use the pinned Lean toolchain and Mathlib revision in this directory. With elan and network access for the initial dependencies, run from the directory containing this README.

~~~sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Examples.lean
~~~

For a separate clean rebuild and kernel replay, run the following after the dependencies are available. Python 3.10+ and its standard library suffice.

~~~sh
lake env python3 check.py --jobs 2 --replay
~~~

The check script compiles every local module into a fresh temporary directory with that directory first on the import path. It checks the audit, then runs the Lean distribution's leanchecker on the Spectral modules. The replay uses the imported Mathlib environment. The included logs came from direct invocation with a locally prepared Mathlib checkout and compiled dependencies on LEAN_PATH. The clean run used three build workers.

The optional single-file edition compiles in the same Mathlib environment as a separate file. Its declarations have the same names, so importing it together with the split project is unnecessary.

## Audit

All 23 modules rebuilt and passed kernel replay. The 18 inspected declarations in Audit.lean reported only propext, Classical.choice and Quot.sound. There are no proof holes, custom axioms or native_decide proofs. The example pair has a separate axiom report. The reports directory includes the console output of the modular rebuild, the examples and the standalone build.

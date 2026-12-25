# Spectral thresholds and almost-sure extinction

*Polynomial-time algorithms from approximate fixed points* · Research draft · Contributor [aravindkarthigeyan](https://github.com/aravindkarthigeyan)

[Read the paper](paper/spectral-games.pdf) · [Main Lean theorems](SpectralGames/Spectral/Results.lean) · [Verification report](SpectralReview/REVIEW.md) · [Kernel replay](SpectralReview/replay.log) · [LaTeX source ZIP](https://github.com/aravindkarthigeyan/spectral-games-lean/raw/refs/heads/main/paper/spectral-games-hexagon.zip)

A population in which every individual has one child survives forever. If each individual independently has either zero or two children with equal probability, extinction is almost sure. Both laws have mean one. What information about the offspring law is missing from the mean matrix?

The paper recovers the distinction by moving each mean row a small distance toward a possible offspring vector. The spectral test works even when the starting type can reach only part of the population graph. A single approximate fixed point answers the question for every starting type.

## Results

* **Strict spectral comparison.** Given nonnegative rational matrices with independently selectable rows, decide whether $\min_A\max_B\rho(AB)<t$ for a rational threshold $t$. Equality gives a negative answer.
* **Almost-sure extinction.** For a finite turn-based branching simple stochastic game, find all types from which the extinction player can force extinction with probability one. Section 10 gives the corresponding termination result for one-exit recursive simple stochastic games.

The algorithms take explicit lists with binary input data. Sections 8 and 9 give the evaluation algorithm and the bit complexity proof. The search step invokes [OpenAI, Theorem 8](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf). The game interpretations use [Asarin et al.](https://arxiv.org/abs/1506.04885) and [Etessami and Yannakakis, Section 9](https://homepages.inf.ed.ac.uk/kousha/j_sub_rmdp_rssg.pdf).

## What Lean checks

| Declaration | Conclusion |
| --- | --- |
| [`Spectral.entropy_decode`](SpectralGames/Spectral/Results.lean) | The integer decoder agrees with strict comparison using Mathlib's complex spectral radius. |
| [`Spectral.Branch.Law.extinction_iff_below`](SpectralGames/Spectral/BranchGlobal.lean) | Survival tends to zero exactly when a selection of offspring vectors makes the reachable perturbed block subcritical. |
| [`Spectral.Branch.Game.branching_decode`](SpectralGames/Spectral/Results.lean) | The decoder determines extinction for the static policy quantifiers at each starting type. |
| [`Spectral.unit_oracle_precision`](SpectralGames/Spectral/Precision.lean) | Four guard bits for the inner exponential and logarithm approximations suffice for the oracle reply. |

The decoders work for **every** dyadic point satisfying the required residual bound. [Bridge.lean](SpectralReview/Bridge.lean) proves the existence of short witnesses and relates the reachable spectral test to Mathlib's complex spectral radius.

The formalization covers the reductions and precision estimates. The polynomial-time search theorem, machine costs, interpretation of survival on infinite histories, and steps from static policies to unrestricted strategies lie outside the Lean proof. The [Python evaluator](SpectralReview/oracle.py) implements individual oracle calls.

## Reproduce the checks

The [recorded recheck](SpectralReview/replay.log) rebuilt and replayed 23 Lean modules. The 18 [audited declarations](SpectralGames/Audit.lean) and five [supplementary results](SpectralReview/bridge.log) reported only `propext`, `Classical.choice` and `Quot.sound`. The project pins Lean 4.34.1 and a [Mathlib revision](SpectralGames/lakefile.toml).

With [elan](https://github.com/leanprover/elan) and Python 3.10 or later, start in the repository root. The initial dependency setup needs network access.

```sh
cd SpectralGames
lake update
lake exe cache get
lake env python3 ../SpectralReview/recheck.py
```

For a quick check from the repository root using only the Python standard library, run the following commands. The first checks the archived sources and verification records. The other two rerun the numerical and exact finite tests.

```sh
python3 SpectralReview/verify.py
python3 SpectralReview/test_oracle.py
python3 SpectralReview/check_blocks.py
```

The [original project guide](SpectralGames/README.md) uses the working title *Exact thresholds from approximate fixed points*. It is preserved with the original checksums, [standalone source](SpectralGames.lean), [project archive](SpectralGames.zip) and [audit](SpectralGames-Audit.txt).

## Rebuild the paper

The [LaTeX source](paper/main.tex) has an inline bibliography. The [vector figure](paper/offspring.pdf) is included. Run pdfLaTeX twice.

```sh
cd paper
pdflatex -no-shell-escape -halt-on-error -jobname=spectral-games main.tex
pdflatex -no-shell-escape -halt-on-error -jobname=spectral-games main.tex
```

The [Hexagon archive](paper/spectral-games-hexagon.zip) contains just the TeX file and figure. The manuscript and figure are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This license statement applies only to those materials.

An AI assistant drafted the manuscript from the supplied Lean development and references, checked the formal artifacts and prepared this release. The draft makes no claim of research priority.

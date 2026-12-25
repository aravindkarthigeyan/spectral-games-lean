# Spectral games · independent check

## Conclusion

Both mathematical reductions hold in the supplied Lean model. The reported theorem names and the strict boundary are correct. The supplied files **do not contain an end-to-end Lean proof of membership in P**. They do provide what is needed to invoke a known external fixed-point theorem. The argument below gives the intervening bit-cost estimates for explicit, binary rational inputs. It makes no claim of priority.

| Question | Verdict | Evidence |
| --- | --- | --- |
| Does the spectral comparison use the ordinary complex spectral radius? | Yes, over nonnegative matrices with independent row menus. Equality fails the strict test. | [Entropy](../SpectralGames/Spectral/Entropy.lean), [final decoders](../SpectralGames/Spectral/Results.lean) |
| What happens at a critical branching component? | Survival can persist if every outcome has exactly one child **within that component**. The perturbation detects the distinction. | [Connected case](../SpectralGames/Spectral/Connect.lean), [global case](../SpectralGames/Spectral/BranchGlobal.lean) |
| Can a bad component that is unreachable from the start change the answer? | No. The tested principal submatrix is restricted to reachable types. | [Reachability](../SpectralGames/Spectral/Reach.lean), [additional complex-radius corollary](Bridge.lean) |
| Could the answer hypothesis be empty? | No. There is a dyadic witness of polynomial length for each valid input. | [Unit cube](../SpectralGames/Spectral/Unit.lean), [short witnesses](Bridge.lean) |
| Is a fast search implemented? | The Lean development gives a correctness test and an existence proof. The new Python code implements individual map evaluations. Search time comes from the external paper. | [Precision](../SpectralGames/Spectral/Precision.lean), [evaluator](oracle.py) |

## What the two statements quantify over

**Spectral threshold.** For finite nonempty menus, one action may be chosen independently at each row of $A$ and of $B$. The first matrix has shape $n$ by $r$ with $n>0$, and the second $r$ by $n$. The formal target is

$$
\exists p\;\forall q\quad \rho(A_p B_q)<t.
$$

Finiteness identifies this with the minimum of the maximum spectral radii being strictly below $t$. The theorem takes $d,e>0$, scaled integral entries bounded by $U,V$ and $s=d\cdot e\cdot t\ge 1$ integral. For positive rational $t$, include the denominator of $t$ in $d$. For $t\le 0$ return false by nonnegativity. A finite list of **coupled whole matrices** is a different problem. For instance, both diagonal matrices with diagonals $(1,0)$ and $(0,1)$ have radius one. Treating their rows as independent permits the zero matrix, changing the answer at $t=1/2$ with $B$ the identity.

**Branching.** For a fixed law, $D$ clears the mean entries, $U$ bounds them after scaling and $n$ bounds the number of types. Select a supported offspring vector $k_i$ at each type. With

$$
\eta=\frac1{8D n! (D+U+1)^n},\qquad M'_{i,*}=(1-\eta)M_{i,*}+\eta k_i,
$$

the limit of the finite-generation survival recurrence from $i$ is zero if and only if **some** selector gives $\rho(M'_{R(i),R(i)})<1$. Support is unchanged. The selection can be glued across the reachable strongly connected components. A component with supercritical mean remains an obstruction under this prescribed perturbation. In a critical component, the obstruction is exactly the deterministic count of one internal child per individual, even if the number of children outside the component varies. In the one-type example, a certain single child forces perturbed mean one, whereas a fair choice of zero or two children permits the perturbed mean $1-\eta$.

In the game, the quantifier order at each start is **there exists an extinction policy, for every survival policy, there exists an outcome selector**. The selector is a mathematical witness after fixing both policies. It is allowed to vary with them. One approximate vector answers all starts. The theorem does not require a single witnessing policy to work at all starts. The policies are pure and type-dependent. The project proves the generation limit and its dual least-fixed-point property, without constructing a probability space of infinite histories.

## From the Lean results to an ordinary bit algorithm

Assume an explicit listing of types, row menus, actions and outcomes, with binary integers and rational entries. Zero-probability outcomes are omitted. Products of all denominators in a list have bit length at most the sum of the input bit lengths plus one. Clearing denominators, checking row totals, and scaling the threshold take polynomial bit time. No algorithm below enumerates full policies.

1. **Form the row map.** In the matrix case scale $A$ and $B$ and compute $F(x)=\min_A A(\max_B Bx)$ componentwise. The scaled product entries are bounded by $rUV$. In the branching game let $W$ bound the offspring counts and take $U=DW$ for the perturbation. Put $E=8D n!(D+DW+1)^n$ and $s=DE$. With mass numerators $p_o$ summing to $D$, the transformed integer row for choice $k$ is $(E-1)\sum_o p_o k_o+Dk$. Its entries are at most $sW$. Minimize its dot product over outcomes, then optimize over actions according to the owner. The factorial has $O(n\log(n+1))$ bits. All these bounds have polynomial bit lengths, even when counts are large.
2. **Set the precision.** Let $L$ be the bound on the new matrix entries, choose $b=\lceil\log_2(s+L+1)\rceil$, and put $K=8n!(s+L+1)^n$, $\lambda=s-2/K$. Lean's parameters are $a=3+n^2+bn$, $H=1+a(n+1)$, $C=H+n(b+1)+2$ and $k=2+a+b+C$. The values $C$ and $k$ themselves are polynomial. The normalized map sends $z$ to $2\min(C,\log\max(1,F(\exp(C(z+1)/2))/\lambda))/C-1$, coordinate by coordinate. Lean proves that this is a nonexpansive self-map of the cube in maximum norm.
3. **Answer one evaluation query.** For a dyadic cube point and precision $m$, approximate the inner exponentials and the logarithms at the resulting rational arguments to absolute error $2^{-(m+4)}$. Use exact rational row sums and comparisons between these stages. The theorem `unit_oracle_precision` proves that final rounding and projection give a cube point on the $m$-bit grid within $2^{-m}$ of the true map.
4. **Search externally.** The second clause of [OpenAI, Theorem 8, p. 38](https://mathcommunity.github.io/oai-math-revised/papers/Strongly-polynomial-linear-programming-November-24-2026/paper.pdf#page=38) returns a dyadic cube point of residual at most $2^{-k}$ in deterministic polynomial bit time with such an oracle. The relevant guarantee is residual, so proximity to any particular fixed point is unnecessary. The theorem bounds communication, including precision requests. Thus both the number and size of calls are polynomial. Substituting the evaluator from step 3 preserves polynomial time.
5. **Decode exactly.** Write the output coordinate as $u_i/2^{m_i}$. Test $C(u_i+2^{m_i})<2H\,2^{m_i}$ at every required index. The output grid is written explicitly, so its bit length bounds the cost of shifting and comparing. Use all indices for the global threshold, or the requested singleton for extinction. The supplied Lean decoders prove this comparison against the target for every valid answer.

### Why the evaluation routine has polynomial bit cost

The reference code in [oracle.py](oracle.py) uses exact fractions for every operation. For $0\le x\le C$, sum the first $N=\max(6\lceil x\rceil,m+6)$ Taylor terms of $e^x$. The first omitted term is bounded by $(ex/N)^N\le 2^{-N}$ using $N!\ge(N/e)^N$. Later ratios are at most $1/6$, hence the tail is at most $2^{1-N}$. Flooring to a grid with $m+6$ fractional bits adds less than $2^{-(m+6)}$. A common denominator divides $N!$ times the $N$th power of the input denominator. The integer part has $O(C+1)$ bits.

The rational logarithm argument $w$ is at least one. Write $w=2^j v$ with $1\le v<2$ by bit lengths and one exact comparison. For $v$ and for $2$, use $t=(v-1)/(v+1)$ and sum $2\sum_{l=0}^{N-1}t^{2l+1}/(2l+1)$. As $0\le t\le1/3$, the tail is at most $2(1/3)^{2N+1}/(1-1/9)<2^{-N}$. With $N=m+6+\operatorname{bitlength}(j+1)$ the sum of the errors in $j\log 2+\log v$ meets the guard-bit bound. A common denominator divides the denominator of $t$ raised to $2N+1$ times the product of the first $N$ odd integers. All intermediate lengths are polynomial in the explicit input, the query length and $m$. These estimates are a mathematical cost argument. The Python code and this runtime analysis have not been formally verified.

## Moving from static to unrestricted play

For the matrix product interpretation use [Asarin et al., Theorems 8, 13 and 16](https://arxiv.org/pdf/1506.04885#page=9). The independent-row condition matters. For extinction use [Etessami and Yannakakis, Theorems 9.1–9.2](https://homepages.inf.ed.ac.uk/kousha/j_sub_rmdp_rssg.pdf#page=47). In a fixed policy pair, independence of the offspring trials gives the probability-generating recurrence. Continuity of probability for the decreasing events that a generation is nonempty gives the survival limit. In the turn-based game, if the extinction value is one, an optimal static maximizer witnesses the Lean predicate. Conversely, play any witness against an optimal static minimizer. The resulting extinction probability is one and cannot exceed the value, so the value is one. This uses optimality for both players. The entropy paper alone does not establish this step.

The conventional P argument is for these explicit threshold problems. It does not address arbitrary probability thresholds, coordinated matrix families, general concurrent games, or strongly polynomial time. The literature search found earlier restricted results including [a bounded number of Despot states](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2017.6) and [fixed rank](https://arxiv.org/abs/2206.09044). No priority assertion is made.

## Local evidence

The original project and standalone edition remain unchanged. [Source checks](verify.py) compare both SHA-256 digests against the supplied audit, check all 32 manifest digests and match all 22 split proof bodies to the standalone edition after removing imports and allowing section wrappers. The 23rd module is the root import file. The checks also compare the actual printed statements and axiom lists. A matching hash establishes consistency with the supplied files, without independently establishing authorship.

The local checks used Lean 4.34.1 on Windows with cached Mathlib at revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The first clean build passed all 23 modules and all 18 axiom reports. Its parallel replay was stopped under memory pressure. The [second clean run](replay.log) passed all 23 modules, all 18 axiom reports and all 23 kernel replays with `LEAN_NUM_THREADS=1`. Lean's bundled `leanchecker` replays local declarations against the imported kernel environment. It uses Lean's own kernel and trusts the installed Mathlib dependencies.

The [standalone output](standalone.log) agrees with the supplied report. [Bridge.lean](Bridge.lean) adds five corollaries. Two identify the reachable test and the generation-limit theorem with Mathlib's complex spectral radius. Three bound the dyadic numerators and compose existence with both decoders, so those corollaries require no supplied answer. The proofs are existential. Read the [five axiom reports](bridge.log) and the [standalone replay](standalone-replay.log). The only axioms reported are `propext`, `Classical.choice` and `Quot.sound`. Both the original [modular example](modular-examples.log) and the [same example importing the standalone file](examples.log) passed.

The Python tests supply additional checks. They have no role in Lean's trusted proof.

- [Numerical regression](test_oracle.py) compared 55 inner approximations and 134 queries with high-precision decimal calculations, including strict equality, rectangular matrices, both owners and disconnected starts. The reference calculation shares the row functions. [Output](oracle.log)
- [Exact two-type regression](check_blocks.py) examined all 2,025 pairs of row laws in which each row draws uniformly from two outcome vectors in $\{0,1,2\}^2$, with repetition. It compared a direct criticality criterion with the perturbed principal-minor tests at both starts. The 4,050 comparisons gave 458 extinction and 3,592 survival cases, including 540 starts with the other type unreachable. [Output](blocks.log)

## Reproduction

From the directory containing the original files and this folder, run the following with Python 3.10 or newer. The first command inspects stored output. The other two rerun the finite tests.

~~~sh
python3 SpectralReview/verify.py
python3 SpectralReview/test_oracle.py
python3 SpectralReview/check_blocks.py
~~~

For a fresh Lean run, use the [pinned project](../SpectralGames/README.md) with its dependencies installed. Run these commands from the same parent directory with elan on the path. Skip the two dependency setup commands if the pinned packages have already been prepared.

~~~sh
cd SpectralGames
lake update
lake exe cache get
lake env python3 ../SpectralReview/recheck.py
~~~

The convenience runner collects the individual commands in one place. The recorded verification used those components directly with the already prepared dependency path. Neither workflow requires downloading a proof object for SpectralGames.

# The minimum signed Wiener index of a tree

Lean 4.24.0 with mathlib v4.24.0. This source project proves the exact minimum for every order from two onward, identifies every minimizing signing and classifies the underlying minimizing trees up to isomorphism. Read the [ten-page preprint](paper/minimum.pdf) or see the [main theorem in Lean](Tree/Theorem.lean).

The mathematical question appears in [Orden, Section 6, Question 2](https://aixiv.online/html/2612.05118v1). The two-level signed family and its cost are from [Guo, Wang and Wang](https://arxiv.org/abs/2208.01984). This project establishes the universal lower bound, all equality cases and the exact branch rule.

**Preprint · 22 December 2026**

I initiated and coordinated this project. I used Codex (GPT 6.3 Astra) to write the verification code, generate the proof, formalize it in Lean, and prepare the manuscript and figure.

## Main result

An alternating path is the unique minimizing tree through order 28. At order 29 it ties with a tree having six branches. From order 30 onward, every minimizing tree consists of a center, its branch vertices and leaves distributed as evenly as possible among the branches. Give the central edges signs in counts differing by at most one. Give the leaf edges on each branch the sign opposite its central edge.

For an order $n$ from 29 onward, let $r$ be the integer part of the square root of $n$, put $h=n-r^2$, and let $c=3$ for even $r$ and $c=2$ for odd $r$. The allowed numbers of branches are given by two rules.

* Include $r$ if $h$ is at most $c$.
* Include $r+1$ if $h$ is at least $c$, or if $n$ is an odd square.

Both conditions hold at a tie. For example, at 31 vertices the unique winner has six branches with four leaves each and score 234. At 39 vertices both six and seven branches work, giving two different trees of score 350.

Theorem 1.1 on page 2 states the classification. Section 3 controls vertices with repeated signs and Section 4 excludes every other equality case. Corrections, missing references and checks of the statement are welcome in [Issues](https://github.com/ndstab/signed-tree-minimum/issues).

## Direct answer to Orden’s question

Start with [Tree/Orden.lean](Tree/Orden.lean). Appendix B of the preprint connects the formal statements to the paper.

* `Orden.Wstar_spec` minimizes over all assignments of one Boolean per undirected edge for each fixed input tree. `Audit.spiro_distance` checks the minimum over simple paths using edge lists.
* `Orden.minimum` minimizes the resulting values over all trees of a given order. `Audit.nested_minimum` writes this using the quotient-and-remainder version of the formula.
* `Orden.question2` characterizes an arbitrary tree with at least 31 vertices by comparison against every tree of the same order. `Orden.Listed` contains only arithmetic, unsigned adjacency and a bijective labeling.
* `Audit.order31` proves that at order 31 exactly the tree with six branches of four leaves each has best score 234.

The build log is from a clean project build using the pinned dependency cache. The project replay checks 39 modules. The statements in Audit.lean are checked separately by the verification script. To check the integrity of the files after extraction, run `shasum -a 256 -c SHA256SUMS`.

## Reproduce the verification

Start in this directory with Lean's **elan** toolchain manager, Git and Bash available. The project pins Lean and its dependencies. The first run needs network access to fetch them. Compiled dependencies and local build artifacts are deliberately excluded.

```bash
bash fetch.sh
bash verify.sh
```

The first command asks mathlib for the cache of the modules used here. The second performs these checks, also runnable separately.

```bash
lake build
lake env lean -t0 Audit.lean
lake env bash replay.sh
```

The last step can take several minutes. It traverses Lean's import order, starts a separate process for each module, loads its original imports, and asks Lean's own kernel to replay its declarations. This respects the scope of private names. It rejects project axioms and unsafe or partial declarations. A final audit collects the transitive axioms of every project theorem and rejects anything outside `propext`, `Classical.choice`, and `Quot.sound`. This is a second pass with the same kernel. The project trusts Lean and its pinned dependencies. No external prover, C++ search, or Python calculation supplies a proof term.

The `evidence` folder records the build, public types, axiom checks and replay from the verification run. The scripts use the Lean version in `lean-toolchain`. The pinned mathlib revision is `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

## Proof structure

The proof counts long paths, shows that equality forces a common center, and determines the exact branch thresholds near perfect squares.

1. [Account](Tree/Account.lean) partitions ordered pairs using the unique neighbors of the two ends of the route. [Row](Tree/Row.lean) proves the long-path payment in the mixed case. [Unmixed](Tree/Unmixed.lean) handles two-ended extensions and proves that indirect payment is strictly too costly at equality.
2. [Large](Tree/Large.lean) and [Branch](Tree/Branch.lean) exclude the discarded low-degree vertices. [AttainRigidity](Tree/AttainRigidity.lean) forces the unique minority edges to meet at the same vertex. [Attain](Tree/Attain.lean) proves the converse for any balanced leaf and sign assignments.
3. [Mixed](Tree/Mixed.lean) proves a direct integer comparison from order 49. Smaller cases use kernel reduction. [BranchDiff](Tree/BranchDiff.lean) and [BranchRule](Tree/BranchRule.lean) prove the exact branch thresholds. The preprint gives the integer inequalities in Table 1. Lean verifies the bounds directly. Appendix A reproduces the small comparisons in Python.
4. Boundary cases in [Audit.lean](Audit.lean) include the impossible score 221 at order 30, the suboptimal five-branch choice at 31, the tie at 39, and the tie, strict inequality and tie at 49, 50 and 51. The supplementary test program in `paper/pathcap.cpp` uses only the path score to prune and reverses the order of the splits. The scores and counts still match through order 39. At 39 it explores 42,185,878 transitions versus 7,091,274 in the first run.

Run `python3 paper/finite.py` from the project root for the integer comparisons in Appendix A. To repeat the second search in Appendix B, use the following commands in the `paper` directory with Clang.

```bash
clang++ -O2 -std=c++17 -fsanitize=undefined -fno-sanitize-recover=all pathcap.cpp -o pathcap
./pathcap 39 > rerun-pathcap.csv
diff pathcap.csv rerun-pathcap.csv
```

## Scope

The main mathematical result is formally proved. The historical narrative, novelty, performance counts and correctness of the separate search programs are outside the Lean theorem. The preprint has not undergone independent human peer review.

## Paper and verification

The preprint and figure are in the paper directory. To typeset it, change into that directory and run `pdflatex minimum.tex` three times. Verification scripts are run in the project root.

## Matching the paper to this proof

Appendix B on page 9 prints the SHA-256 digest of `PROOF.sha256`. Compare it to the first command below. The second verifies every proof file, build specification and verification script against that manifest.

```bash
shasum -a 256 PROOF.sha256
shasum -a 256 -c PROOF.sha256
```

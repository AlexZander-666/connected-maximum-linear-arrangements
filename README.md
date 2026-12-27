# Maximum linear arrangements of connected graphs with a prescribed number of edges

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology. Version 1.0.0.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](formal/P71.lean) · [Proof contracts](formal/Contracts.lean)

For a connected simple graph on positions 1 through n with m edges, maximize the sum of edge lengths. Theorem 1 gives the maximum and counts all attaining position edge sets by independent choices at each length. Corollary 2 treats prescribed edges. At n = 5, m = 5 the maximum is 14 and there are three distinct optimal sets.

## Reproduction

Use Python 3.11 or later. Run the following from a fresh checkout with Git, Lean via elan and the pinned dependencies. The first command computes an example. The remaining commands fetch the locked dependencies and their cache, then rebuild this project's modules and replay them individually.

~~~sh
python3 -IB solve.py 5 5 --witness
(cd formal && lake exe cache get)
python3 -IB verify.py
~~~

If a trusted cache of the nine exact dependency Git checkouts is already available, replace the last two commands by running verify.py with the absolute path of that packages directory as its only argument. This offline mode exposes prebuilt libraries via Lake package overrides. It checks Git revisions and tracked changes twice. The unused Cli dependency can lack compiled objects. Neither mode authenticates the provenance of cached objects. Run each mode in a fresh checkout. Local outputs appear in results/. For the paper run pdflatex twice from paper/ on main.tex.

## Proof map

* [Positions and thresholds](formal/P71Basic.lean) use increasing endpoint pairs. Connectivity means that every coloring constant along each edge is constant. [The labeling bridge](formal/P71Labels.lean) proves equivalence to walk connectivity for simple graphs and bijections onto the position interval.
* [Rank](formal/P71Rank.lean) and [endpoint constraints](formal/P71Ends.lean) bound every long-edge prefix and force incidence at tight thresholds. [Optimality](formal/P71Optimal.lean) constructs one joint witness. [Counting](formal/P71Count.lean) uses actual selected edges, with a bijection to the maximizers defined by direct comparison.
* [Prefix extension](formal/P71Prefix.lean), [forbidden edges](formal/FreeEdges.lean), [fixed graphs](formal/FixedGraph.lean), [domain](formal/P71Domain.lean) and [calibration](formal/P71Calibration.lean) give the additional criteria and special values. The small isomorphism descriptions are checked directly in the paper. The Python examples supply no premise to Lean.
* [Audit](P71Audit.lean) reads every explicit declaration and its transitive axioms. The allowed baseline is propext, Classical.choice and Quot.sound. The Python inventory check assumes the declaration syntax of this edition.

## Attribution and terms

The paper cites the tree bound of Ferrer-i-Cancho, Gómez-Rodríguez and Esteban and the unicyclic results of Xu. The proofs here are self-contained. The authors license the manuscript under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and the original code under [Apache-2.0](LICENSE). Dependencies retain their own licenses and are distributed separately.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。Xiaojuan Luo supervised the research direction.

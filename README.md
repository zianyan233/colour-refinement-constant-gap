# A constant additive gap for distinguishing graphs by colour refinement

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Main theorem](lean/Complete.lean#L543) · [Proof map and verification](verification/README.md)

**Yuanhongde Wang** · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481) · Independent preprint

For every integer **n ≥ 81**, there are two simple undirected graphs on **n vertices each**, of maximum degree at most four, whose colour histograms **first differ in round n − 66**. Round zero assigns one common colour. Run colour refinement (1-WL) on the disjoint union and compare the multiplicities in its two summands.

## Problem source

Sandra Kiefer and T. Devini de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement*, [SODA 2026, DOI 10.1137/1.9781611978971.18](https://doi.org/10.1137/1.9781611978971.18). The precise question is in the closing discussion of [§8, pp. 39–40, after Theorem 8.1 in arXiv:2510.20802v1](https://arxiv.org/pdf/2510.20802v1#page=39): can one fixed additive gap work for every sufficiently large order?

The answer is yes. This does not optimise the gap, require both graphs to be connected or long-refinement graphs, or settle the separate classification questions in that paper. SODA 2026 is the venue of the source problem, **not** the publication venue of this preprint.

## Construction

In the first family of [Kiefer and McKay](https://doi.org/10.4230/LIPIcs.ICALP.2020.73), one pair of vertices splits late. Attach equal cycles at every degree-two vertex, then switch two tip edges in just one copy of the graph. The new edges cannot affect the colour histograms until the late split has travelled down the arms. Six choices of arm length, with equal isolated-vertex padding on both sides, cover all orders starting at 81.

## Reproduce the checks

Use Bash, Git, Python 3.10 or later (standard library only) and Lean via elan. The [toolchain](lean/lean-toolchain) pins Lean 4.33.1; the [Lake manifest](lean/lake-manifest.json) fixes Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root:

```sh
(cd lean && lake exe cache get Mathlib.Data.Multiset.Defs)
bash verify.sh
```

The first command obtains the dependency cache. If the cache is unavailable, use `(cd lean && lake build Mathlib.Data.Multiset.Defs)` instead. The verifier creates a new project output directory, builds serially, checks the expected axiom reports and theorem signatures, and compares both exact computations with [the reference results](verification/results.txt). To run just the combinatorial checks:

```sh
python3 -E -B verification/rounds.py
python3 -E -B verification/blocks.py
```

The scripts use assertions. Do not use `-O` or `-OO`. The documented commands ignore `PYTHONOPTIMIZE`.

## Verification status

A fresh two-stage replay of the proof sources compiled all **11 modules**. The 37 core probes used only standard axioms; the three Mathlib identifications used no axioms. Lean issued three unused-parameter warnings on the preserved public helper signatures in [Complete.lean](lean/Complete.lean): `upA` (line 39), `upB` (80) and `upC` (121). No warning was suppressed. Both exact programs checked the 120 orders from 81 to 200; the first additionally verified 20 complete base schedules. These finite checks do not replace the proof for arbitrary n.

AI assistance was used extensively in the mathematical development, writing, formalisation and verification. This is an independent preprint, not a peer-reviewed publication.

[MIT licence](LICENSE) · [Citation](CITATION.cff)

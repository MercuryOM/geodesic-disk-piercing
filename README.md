# Four Points Suffice to Pierce Pairwise Intersecting Geodesic Disks in a Simple Polygon

**Candidate proof · v1.0 · 23 December 2026**

**MercuryOM** · [English preprint](paper.pdf) · [LaTeX source](paper.tex) · [Chinese supporting notes](Manuscript.zh.md)

The English paper is the primary text. The theorem has not been peer reviewed or formalized in Lean. The code checks finite numerical claims. It does not verify the geometric reductions.

## Claim

Let P be a closed simple polygon without holes, with its intrinsic Euclidean path metric. For any finite family of pairwise intersecting closed metric balls in P, with arbitrary nonnegative radii, there is a set of at most four points of P meeting every ball. Some families require four points.

The previously published [five-point bound](https://doi.org/10.1016/j.comgeo.2022.101947) concerns arbitrary radii. The [three-point theorem](https://doi.org/10.1016/j.comgeo.2025.102209) concerns equal radii.

## How to check the argument

1. [Lower bound](lower/lower.md). A convex square contains 16 ordinary disks. Enumerating realizable coverage masks rules out every three-point transversal. The input is integer data. No claim about earlier lower-bound constructions is needed.
2. [Geometry](tools/tools.md). Minimize the maximum signed excess of distance over radius. A nonpositive minimum gives a common point. Otherwise normalize the minimum to one. The three supporting disks come from [Lemma 2 of the five-point paper](https://arxiv.org/pdf/2112.05962). The directions are initial directions of shortest paths.
3. [Interior case](interior/interior.md). If the minimizing center is at distance at least four from the boundary, a four-point configuration suffices. The associated [support-line lemma](interior/support.md) is also used in the last case.
4. [Angular reduction](angular/angular.md). Split directions at the reversals of the three support directions. For a gap of width L with cos(L/2) at least 0.13, either the disks assigned to the gap and missing the center have a common point or the entire family can be pierced by four points.
5. [Remaining gaps](final/proof.md). In a hypothetical counterexample some gap must fail the common-point test. Inside that gap compare the minimum of (radius minus one) divided by center distance with a tabulated threshold. A small value supplies a visible region for a four-point certificate. Otherwise the proposed proof constructs a common point for the gap. This is the main step to scrutinize. If every gap passes, one point per gap and the minimizing center suffice.

## Reproduction

Unzip the archive and run Python 3.10 or later, with assertions enabled, from the directory containing this file.

~~~sh
python -B check.py
~~~

No network, compiler or external packages are required. The saved tables are checked with integer and rational arithmetic. The C++ search in final/ is optional and overwrites its output if run. Use a separate copy for exploration. SHA256SUMS checks file integrity, not authorship.

## Scope and provenance

The author directed the research, collected relevant papers, helped choose the approaches and performed preliminary manual checks. OpenAI GPT models in Codex contributed substantially to mathematical arguments, examples, programming, computational checks, critique, translation and writing. Those checks are not external peer review. This draft includes corrections to the visible-ray condition, the moving projection limit, and a derivative bound. See [review notes](NOTES.md). All rights reserved.
 
[Chinese manuscript in one file](Manuscript.zh.md)

# Verification software 1.0.0

**Yutong Ai** · Four points suffice to pierce pairwise intersecting geodesic disks in a simple polygon

[Download release files](https://github.com/MercuryOM/geodesic-disk-piercing/releases/tag/verification-1.0.0) · [Read the earlier preprint](https://doi.org/10.5281/zenodo.25567087)

This directory contains the simplified formal argument. Its version is independent of the earlier preprint v2.0. The theorem and the sixteen-disk instance are unchanged. The local candidates and the checks for four-point layouts have changed.

## What is proved?

Read [Problem.lean](solution/Problem.lean) first. A region is the filled side of a single simple polygonal boundary. Bound(k) asks for at most k points in that region meeting every disk of a finite pairwise intersecting family. The radii are arbitrary nonnegative reals. A disk includes its boundary. In [Answer.lean](solution/Answer.lean), DCG.answer proves that Bound(k) holds exactly for k at least four.

| Question | Entry point |
|---|---|
| How do finite polygonal paths give closed intrinsic balls? | [MetricBridge](solution/MetricBridge.lean) |
| Why four points suffice | [Mixed](solution/Mixed.lean), Piercing.Simplified.mixed_upper |
| Where is a sample layout? | [BookA0](solution/BookA0.lean), [NearA0](solution/NearA0.lean), [ArcSeam](solution/ArcSeam.lean) |
| Why three points can fail | [Witness](solution/Witness.lean), [Necessary](solution/Necessary.lean), [Tree](solution/Tree.lean) |
| Where is the arbitrary-family corollary? | [Arbitrary](solution/Arbitrary.lean), DCG.arbitrary, outside the finite export |

## Replay the exported theorem

Use **Lean-Checked.zip** from the release. The repository checkout and Lean-Source.zip omit the large exports. Use Python 3.11+ and the [Lean 4.38.0-rc1 distribution](https://github.com/leanprover/lean4/releases/tag/v4.38.0-rc1) at commit 4b0b4e960f459d46bcc702df65fcda065cba602f. In the extracted folder run

    python replay.py "/absolute/path/to/lean/bin"

Supply the actual bin directory containing leanchecker, con-ron and con-leche. If these three matching programs are already on PATH, run python replay.py. The script verifies SHA256SUMS, then runs the Lean kernel and both external checkers. The latter compare the solution against a challenge. Expect successful exits, 38,426 solution declarations accepted by each comparator and the challenge DCG.answer justified by the solution. The programs are distributed with the same toolchain. Export replay needs no Mathlib build. It covers the finite statement and its transitive proof, not the interpretation of the geometric definitions or every expository calculation.

**Separation matters.** The two Problem.lean files are byte-identical. The separate comparison/Challenge.lean deliberately postulates the target. Never add comparison/ to the solution search path. The solution proves the target from the two bounds. The reported axioms for the answer are propext, Classical.choice and Quot.sound.

## Rebuild from sources

Use Lean-Source.zip, Lean-Checked.zip or this directory. In addition to the toolchain above you need Git and an existing Lake packages directory with Mathlib and its dependencies checked out at [these revisions](dependencies.json). The compiled dependencies must be available in their usual .lake/build/lib/lean directories. Use a clean package tree for this toolchain. The helper checks Git revisions and assumes that the dependency sources and caches are trustworthy. It does not download or rebuild Mathlib.

    python rebuild.py "/absolute/path/to/lean/bin" "/path/to/.lake/packages" "/new/output/directory" --jobs 3

Use a fresh output directory. This builds two isolated module trees, including the arbitrary-family corollary, and writes per-module logs and two exports. To test the newly generated files, change into the output directory with the matching bin on PATH and run

    leanchecker --from-export exactM.jsonl
    con-ron --verified --jobs=3 --compare challenge.jsonl exactM.jsonl
    con-leche --verified --jobs=3 --compare challenge.jsonl exactM.jsonl

Arithmetic-Checks.zip supplies separate Python checks. See its README for their scope. See RIGHTS.txt and third-party/ATTRIBUTION.txt for attribution and licensing.

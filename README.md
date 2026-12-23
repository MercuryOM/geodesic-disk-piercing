# Four Points Suffice to Pierce Pairwise Intersecting Geodesic Disks in a Simple Polygon

**MercuryOM · v2.0 · 23 December 2026 · Preprint with a Lean 4 proof · Not peer reviewed**

Four points always suffice for a pairwise intersecting family of closed geodesic disks of arbitrary nonnegative radii in a simple polygon. Three can fail even in a square. The upper bound allows infinite families and boundary points.

[English preprint](paper.pdf) · [Expanded theorem statements](Lean/Statement.lean) · [Final proof](Lean/Exact.lean) · [Checked archive](https://github.com/MercuryOM/geodesic-disk-piercing/releases/download/v2.0/Piercing-Four-Checked.zip)

**Correction.** Version 1 has a sign error in Section 5. The affected proof and certificates have been replaced. The conclusion and the 16-disk example are unchanged. See [revision note](CHANGES.md). The old materials remain in the [v1.0 tag](https://github.com/MercuryOM/geodesic-disk-piercing/tree/v1.0) for historical reference.

## Inspect and replay

The PDF outlines the argument. The complete proof is in the 295 Lean modules. Start with Piercing.polygon_four and Piercing.square_witness in Statement.lean. The combined statement is Piercing.sharp in Exact.lean. The repaired estimate is Cap.corrected in ProjectionSign.lean. The catalog proof is in Exact.lean and CellSound.lean.

Extract Piercing-Four-Checked.zip from the release. Use Python 3.11+ and the binaries of Lean 4.38.0-rc1 on PATH in the extracted directory.

~~~text
python -X utf8 -B check_names.py proof.ndjson
leanchecker --from-export proof.ndjson
leanchecker-paranoid --from-export proof.ndjson
~~~

The name and axiom check and both replays returned exit status 0 locally. Expected proof.ndjson SHA-256 is a0781c3ba8ec762a518bfda53357d54541f60424d8af7810e7b0d9998dae16e0. The export lists propext, Quot.sound and Classical.choice. Both replay tools come from the same Lean distribution. No independent peer review is claimed.

The source-only archive omits proof.ndjson. See [source build notes in Chinese](Lean/README.md), [pinned dependencies](Lean/dependencies.json) and [source hashes](Lean/manifest.json). Rebuilding from sources requires precompiled dependencies and adapting local Windows cache paths in the scripts. Replaying the checked archive does not require these caches.

## Contributions

The author directed the project, gathered literature, helped choose approaches and performed preliminary manual checks. OpenAI GPT models contributed substantially to mathematical arguments, experiments, formalization, review and writing. Gemini models assisted with formalization. All rights reserved.

# Four points suffice to pierce pairwise intersecting geodesic disks in a simple polygon

**Yutong Ai** · Discrete geometry · Preprint and verification software · Not peer reviewed

[Read the preprint](https://doi.org/10.5281/zenodo.25567087)   ·   [Verification guide (PDF)](verification/Verification-Guide.pdf)   ·   [Zenodo software DOI](https://doi.org/10.5281/zenodo.25652271)   ·   [Download the verification files](https://github.com/MercuryOM/geodesic-disk-piercing/releases/tag/verification-1.0.0)

Inside a simple polygon, measure distance by the shortest path that stays in the polygon. If every two closed geodesic disks intersect, **four points always suffice** to meet all of them. Three points can fail even in a square. The disks may have different radii, and the upper bound extends to infinite families.

## Check the result

| Goal | Start here | What to look for |
|---|---|---|
| Read the precise problem | [Problem.lean](verification/solution/Problem.lean) and [Answer.lean](verification/solution/Answer.lean) | The finite universal bound holds exactly for integers k ≥ 4. |
| Check the numerical certificates | [Arithmetic-Checks.zip](https://github.com/MercuryOM/geodesic-disk-piercing/releases/download/verification-1.0.0/Arithmetic-Checks.zip) | Extract and run `python verify.py` and `python constants.py` with Python 3.11+. |
| Replay the formal proof | [Lean-Checked.zip](https://github.com/MercuryOM/geodesic-disk-piercing/releases/download/verification-1.0.0/Lean-Checked.zip) | Includes both exports. Use Lean 4.38.0-rc1 and the [replay instructions](verification/README.md). |
| Study or rebuild the proof | [Lean-Source.zip](https://github.com/MercuryOM/geodesic-disk-piercing/releases/download/verification-1.0.0/Lean-Source.zip) | See the [module map and build requirements](verification/README.md). |

The finite export checks `DCG.answer`. [Arbitrary.lean](verification/solution/Arbitrary.lean) gives the separate corollary for arbitrary families. The arithmetic scripts cover finite comparisons. The reductions from geometry to those comparisons require proof.

## The geometric idea

The [previous general upper bound](https://doi.org/10.1016/j.comgeo.2022.101947) was five. Start with the center of a smallest disk meeting every disk. Three supporting directions divide the disks missed by the center into groups. A common point for each group would finish the proof. When a group has no such point, its disks constrain which parts of the polygon are visible. Those constraints allow the four points to be placed afresh.

For sharpness, a sixteen-disk instance has 240 pairwise circle crossings. The best three crossing points hit only fifteen disks. A separate weighted argument certifies the same lower bound in Lean. This problem differs from the [equal-radius case](https://doi.org/10.1016/j.comgeo.2025.102209).

## Which version should I use?

- **Verification software 1.0.0** contains the simplified proof, updated local constructions and coverage tests. Use the [verification directory](verification/) for this argument. Cite the [versioned software archive](https://doi.org/10.5281/zenodo.25652271) when identifying the software.
- **Preprint v2.0** is the earlier [English outline](paper.pdf) and [formalization](Lean/). The [v2 release](https://github.com/MercuryOM/geodesic-disk-piercing/releases/tag/v2.0) and [Zenodo record](https://doi.org/10.5281/zenodo.25567087) remain available. Software version numbers are independent of preprint versions.
- **Preprint v1.0** has a sign error in Section 5. The affected proof and certificates were replaced in v2. See the [correction](CHANGES.md). The theorem and sixteen-disk lower bound are unchanged.

## Contributions and rights

Yutong Ai selected the problem, directed the project, participated in developing and checking the arguments, and led the simplification. OpenAI GPT models contributed substantially to proofs, computation, formalization, review and writing. Google Gemini assisted primarily with Lean formalization. The author takes responsibility for the work.

Copyright 2026 Yutong Ai. All rights reserved in the author's original material. See [rights](verification/RIGHTS.txt) and [third-party notices](verification/third-party/ATTRIBUTION.txt).

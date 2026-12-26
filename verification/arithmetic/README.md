# Arithmetic checks · 1.0.0

Yutong Ai · Four points suffice to pierce pairwise intersecting geodesic disks in a simple polygon

Extract all files together. From this directory run Python 3.11 or later with assertions enabled.

    python verify.py
    python constants.py

Both commands use the standard library. Expect 144 near pieces, 12 excluded edges and 120 far pieces. There are 240 recorded crossings and 140 distinct hit masks. The largest union of three has 15 bits. A second method excludes a three-coloring using 80 forbidden triples. The constants script tests selected numerical estimates.

* rows.json contains layouts, cut points and half-angle parameters. Site coordinates are scaled by 1,000. The angle entries specify intervals in units of 0.00001.
* disks.json gives integer triples (x, y, radius) for the lower bound. Indices start at zero.
* weights.json gives three indices followed by three nonnegative integer weights for each excluded triple.

The scripts test finite computations, including examples illustrating the proof. They do not establish the continuous geometric reductions. The optional draw.py uses NumPy and Matplotlib to regenerate diagrams in figures/. These illustrations do not participate in the arithmetic checks.

The author retains all rights in the original material. See the accompanying RIGHTS.txt or the parent directory and the [release](https://github.com/MercuryOM/geodesic-disk-piercing/releases/tag/verification-1.0.0) for details.

# Revision note for v2.0

**Four points suffice to pierce pairwise intersecting geodesic disks in a simple polygon**

Version 1 contains a sign error in the supporting-direction estimate in Section 5. The proof and the affected certificates in that version should not be relied upon. The statement of the main theorem is unchanged.

In coordinates in which the supporting directions are $(-k,\pm y)$, where $y=\sqrt{1-k^2}$, their smaller inner product with $(X,Y)$ is $-kX-y|Y|$. Thus the radius estimate in the normalization of Section 5 reads

$$r_i\ge 1+d_i(kX+\sqrt{1-k^2}|Y|).$$

The previous expression had $-kX$ in place of $+kX$. The affected cases were reworked and the certificates rebuilt in Lean. The correction requires changes beyond the displayed formula. The lower-bound example is unchanged.

The revised formal proof establishes the upper bound for arbitrary pairwise intersecting families of closed geodesic disks in a simple polygon. A family of sixteen disks in a square shows that three points can fail. See "polygon_four" and "square_witness" in Statement.lean for the expanded statements and "sharp" in Exact.lean for the combined result. Local proof replay does not constitute peer review.


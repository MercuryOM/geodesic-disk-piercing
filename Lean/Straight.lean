import Corners
import Mathlib.Analysis.Convex.StrictConvexBetween
open Set
namespace Piercing

variable {P : Set Plane} {x y z : Plane} {f : ℝ → Plane}

theorem Geodesic.continuous (hf : Geodesic P x y f) (hp : SimpleRegion P) :
    ContinuousOn f timeSet := by
  have hl : LipschitzOnWith ⟨d P x y,d_nonneg _ _ _⟩ f timeSet := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    exact (euclidean_le hp (hf.inside ha) (hf.inside hb)).trans_eq (hf.proportional a ha b hb)
  exact hl.continuousOn

theorem Geodesic.split (hf : Geodesic P x y f)
    {a b c : ℝ} (ha : a ∈ timeSet) (hb : b ∈ timeSet) (hc : c ∈ timeSet)
    (hab : a ≤ b) (hbc : b ≤ c) :
    d P (f a) (f b) + d P (f b) (f c) = d P (f a) (f c) := by
  rw [hf.proportional _ ha _ hb,hf.proportional _ hb _ hc,hf.proportional _ ha _ hc,
    Real.dist_eq,Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hab),
    abs_of_nonpos (sub_nonpos.mpr hbc),abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
  ring

theorem Geodesic.from_start (hf : Geodesic P x y f) {t : ℝ} (ht : t ∈ timeSet) :
    d P x (f t) = t * d P x y := by
  have e := hf.proportional 0 start_mem t ht
  rwa [hf.start,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1,mul_comm] at e

theorem flat_split (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (he : d P x y + d P y z = d P x z) (h : d P x z = dist x z) :
    Wbtw ℝ x y z ∧ d P x y = dist x y ∧ d P y z = dist y z := by
  have a := euclidean_le hp hx hy
  have b := euclidean_le hp hy hz
  have c := dist_triangle x y z
  rw [← dist_add_dist_eq_iff]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem Geodesic.line (hf : Geodesic P x y f) (hp : SimpleRegion P)
    (h : d P x y = dist x y) {t : ℝ} (ht : t ∈ timeSet) :
    f t = linePt x y t := by
  have e := hf.split start_mem ht end_mem ht.1 ht.2
  rw [hf.start,hf.finish] at e
  have hx := hf.inside start_mem
  have hy := hf.inside end_mem
  rw [hf.start] at hx
  rw [hf.finish] at hy
  obtain ⟨⟨a,ha,ea⟩,hl,_⟩ := flat_split hp hx (hf.inside ht) hy e h
  rw [AffineMap.lineMap_apply_module',add_comm] at ea
  change linePt x y a = f t at ea
  by_cases hxy : x = y
  · rw [← ea,hxy]
    simp [linePt]
  have h1 := line_dist x y 0 a
  rw [line_zero,ea,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ha.1] at h1
  rw [hf.from_start ht,h,h1] at hl
  exact ea.symm.trans (congrArg (linePt x y) (mul_right_cancel₀ (dist_ne_zero.mpr hxy) hl).symm)

theorem visible_eq (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) :
    Visible P x y ↔ d P x y = dist x y := by
  refine ⟨Visible.eq_dist,fun h => ?_⟩
  obtain ⟨g,hg⟩ := exists_geodesic hp hx hy
  intro t ht
  rw [← hg.line hp h ht]
  exact hg.inside ht

theorem Geodesic.euclidean_glue (hf : Geodesic P x y f) (hp : SimpleRegion P)
    (hne : x ≠ y) {a t b : ℝ} (ha : a ∈ timeSet) (ht : t ∈ timeSet)
    (hb : b ∈ timeSet) (hat : a < t) (htb : t ≤ b)
    (hl : d P (f 0) (f t) = dist (f 0) (f t))
    (hr : d P (f a) (f b) = dist (f a) (f b)) :
    d P (f 0) (f b) = dist (f 0) (f b) := by
  obtain ⟨e1,_,_⟩ := flat_split hp (hf.inside start_mem) (hf.inside ha)
    (hf.inside ht) (hf.split start_mem ha ht ha.1 hat.le) hl
  obtain ⟨e2,_,er⟩ := flat_split hp (hf.inside ha) (hf.inside ht) (hf.inside hb)
    (hf.split ha ht hb hat.le htb) hr
  have hne' : f a ≠ f t := by
    intro he
    have hx := hf.inside start_mem
    have hy := hf.inside end_mem
    rw [hf.start] at hx
    rw [hf.finish] at hy
    have hpos := mul_pos ((dist_pos.mpr hne).trans_le (euclidean_le hp hx hy))
      (dist_pos.mpr hat.ne)
    rw [← hf.proportional a ha t ht,he,d_self (hf.inside ht)] at hpos
    exact lt_irrefl _ hpos
  rw [← hf.split start_mem ht hb ht.1 htb,hl,er]
  exact dist_add_dist_eq_iff.mpr (e1.trans_expand_right e2 hne')

#print axioms visible_eq
#print axioms Geodesic.euclidean_glue
end Piercing


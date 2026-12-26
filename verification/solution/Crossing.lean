import Arithmetic
import Sweep
open Set
open scoped RealInnerProductSpace
namespace Piercing

variable {P : Set Plane} {x y c o e p q : Plane} {s t r a h z : ℝ}

theorem Visible.symm (v : Visible P x y) : Visible P y x := by
  rwa [visible_iff,segment_symm,← visible_iff]

/-- Distance to c along a visible chord, from a supporting projection
    at the interpolation point alone. -/
theorem chord_convex (hp : SimpleRegion P) (hc : c ∈ P) (hx : x ∈ P) (hy : y ∈ P)
    (vis : Visible P x y) (ht : t ∈ timeSet)
    (hu : UniqueAt P (linePt x y t)) :
    d P c (linePt x y t) ≤ (1-t)*d P c x + t*d P c y := by
  let w := linePt x y t
  have hw : w ∈ P := vis ht
  have bw := (line_between x y ht).mem_segment
  have h1 : Visible P w x := visible_iff.mpr (((convex_segment x y).segment_subset
    bw (left_mem_segment ℝ x y)).trans (visible_iff.mp vis))
  have h2 : Visible P w y := visible_iff.mpr (((convex_segment x y).segment_subset
    bw (right_mem_segment ℝ x y)).trans (visible_iff.mp vis))
  by_cases he : c = w
  · change d P c w ≤ _
    rw [he,d_self hw]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (d_nonneg _ _ _))
      (mul_nonneg ht.1 (d_nonneg _ _ _))
  obtain ⟨F,hF⟩ := radial_exists hp hw hu
  obtain ⟨v,hv⟩ := step_exists hp hw hc he
  have hl := hF.project hp hw hc hx (norm_unit hv.ne) (hF.along _ hc _ hv)
  have hr := hF.project hp hw hc hy (norm_unit hv.ne) (hF.along _ hc _ hv)
  rw [hF.direct hx h1,d_symm P w c] at hl
  rw [hF.direct hy h2,d_symm P w c] at hr
  have cancel : (1-t)*⟪unitDir w v,x-w⟫ + t*⟪unitDir w v,y-w⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right]
    have hw' : (1-t) • (x-w) + t • (y-w) = (0 : Plane) := by
      unfold w linePt
      module
    rw [hw',inner_zero_right]
  change d P c w ≤ _
  linarith only [cancel,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hr ht.1]

theorem ray_point (ht : 0 < t) (hQ : q-o = t • e) (hP : p-o = s • e) :
    p = linePt o q (s/t) := by
  suffices h : p-o = linePt o q (s/t) - o by exact sub_left_inj.mp h
  rw [hP,linePt,add_sub_cancel_left,hQ,smul_smul,div_mul_cancel₀ _ ht.ne']

theorem small_miss (hp : SimpleRegion P) (hc : c ∈ P)
    (hvis : Visible P o p) (he : ‖e‖ = 1) (hQ : q-o = t • e) (hP : p-o = s • e)
    (ht : 0 ≤ t) (hst : t ≤ s) (hr : 0 ≤ r)
    (hb : d P c q ≤ r-a-h*t) (miss : p ∉ geoDisk P c r) : (1+h)*t < s-a := by
  have hm : p ∈ P := by simpa using hvis end_mem
  have hn : r < d P c p := lt_of_not_ge fun h' => miss ((disk_iff hp hc hr).mpr ⟨hm,h'⟩)
  by_cases hs : s = 0
  · have h0 : t = 0 := by linarith
    have h1 : q = o := sub_eq_zero.mp (by rw [hQ,h0,zero_smul])
    have h2 : p = o := sub_eq_zero.mp (by rw [hP,hs,zero_smul])
    rw [h1,h0] at hb
    rw [h2] at hn
    rw [hs,h0]
    linarith
  have hs' := lt_of_le_of_ne (ht.trans hst) (Ne.symm hs)
  have hqseg : q ∈ segment ℝ o p := by
    rw [ray_point hs' hP hQ]
    exact (line_between o p ⟨div_nonneg ht hs'.le,(div_le_one hs').mpr hst⟩).mem_segment
  have hqp : Visible P q p := visible_iff.mpr (((convex_segment o p).segment_subset
    hqseg (right_mem_segment ℝ o p)).trans (visible_iff.mp hvis))
  have hd : d P q p = s-t := by
    rw [hqp.eq_dist,dist_comm,← dist_sub_right p q o,dist_eq_norm,hP,hQ,← sub_smul,norm_smul,
      he,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)]
  exact small_crossing _ _ _ _ _ _ hb (by linarith [d_triangle hp hc ((visible_iff.mp hvis) hqseg) hm])

theorem large_hit (hp : SimpleRegion P) (hc : c ∈ P) (ho : o ∈ P)
    (hq : q ∈ P) (hvis : Visible P o q) (hu : UniqueAt P p)
    (hQ : q-o = t • e) (hP : p-o = s • e)
    (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r)
    (hz : z = d P c o - r) (hb : d P c q ≤ r-z*(t/s-1)) :
    p ∈ geoDisk P c r := by
  have ht := hs.trans_le hst
  have eq := ray_point ht hQ hP
  have hv : s/t ∈ timeSet := ⟨div_nonneg hs.le ht.le,(div_le_one ht).mpr hst⟩
  rw [eq] at hu ⊢
  refine (disk_iff hp hc hr).mpr ⟨hvis hv,?_⟩
  apply (chord_convex hp hc ho hq hvis hv hu).trans
  have m := mul_le_mul_of_nonneg_left hb hv.1
  have E : (1-s/t)*d P c o + (s/t)*(r-z*(t/s-1)) = r := by
    rw [hz]
    field_simp
    ring
  linarith only [m,E]

#print axioms chord_convex
#print axioms small_miss
#print axioms large_hit
end Piercing



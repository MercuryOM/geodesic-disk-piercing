import Unique
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P V : Set Plane} {o c b u v e e' : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {r s s' a t l : ℝ}

private theorem same_ray_vis {x y : Plane} (hx : Visible P o x) (hy : Visible P o y)
    (ex : x-o = t • e) (ey : y-o = l • e) (ht : 0 < t) (hl : 0 < l) : Visible P x y := by
  wlog he : t ≤ l generalizing x y t l
  · exact (this hy hx ey ex hl ht (le_of_not_ge he)).symm
  have h : x ∈ segment ℝ o y := by
    rw [ray_point hl ey ex]
    exact (line_between o y ⟨div_nonneg ht.le hl.le,(div_le_one hl).mpr he⟩).mem_segment
  exact visible_iff.mpr (((convex_segment o y).segment_subset h
    (right_mem_segment ℝ o y)).trans (visible_iff.mp hy))

theorem Sweep.on_axis (H : Sweep P o c b u v r s F f) (hv : Corners P V)
    (he : ‖e‖ = 1) (h : Ordinary V o e) (hside : 0 < ⟪u+v,e⟫)
    (ha : a ∈ timeSet) (h0 : axis e (F (f a)) = 0) :
    Visible P o (f a) ∧ ∃ t : ℝ, 0 < t ∧ f a-o = t • e := by
  obtain ⟨k,hk⟩ := parallel_of_zero he h0
  have h1 := H.positive.trans_le (H.project ha).1
  rw [hk,real_inner_smul_right] at h1
  have h2 := pos_of_mul_pos_left h1 hside.le
  have vis := H.radial.ordinary_visible H.region hv H.base (H.path.inside ha) h h2 hk
  exact ⟨vis,k,h2,(H.radial.direct (H.path.inside ha) vis).symm.trans hk⟩

private theorem axis_zero (e : Plane) : axis e e = 0 := by change det2 _ _ = 0; unfold det2; ring

theorem Sweep.no_excursion (H : Sweep P o c b u v r s F f) (hv : Corners P V)
    (he : ‖e‖ = 1) (h : Ordinary V o e) (hside : 0 < ⟪u+v,e⟫)
    (ha : a ∈ timeSet) (ht : t ∈ timeSet) (hl : l ∈ timeSet) (hat : a ≤ t) (htl : t ≤ l)
    (ha0 : axis e (F (f a)) = 0) (hl0 : axis e (F (f l)) = 0) :
    axis e (F (f t)) = 0 := by
  obtain ⟨h1,i,hi,ei⟩ := H.on_axis hv he h hside ha ha0
  obtain ⟨h2,j,hj,ej⟩ := H.on_axis hv he h hside hl hl0
  have vis := same_ray_vis h1 h2 ei ej hi hj
  have split := H.path.split ha ht hl hat htl
  rw [vis.eq_dist] at split
  have hdist : dist (F (f a)) (F (f l)) = dist (f a) (f l) := by
    rw [H.radial.direct (H.path.inside ha) h1,H.radial.direct (H.path.inside hl) h2,dist_sub_right]
  have eq : Wbtw ℝ (F (f a)) (F (f t)) (F (f l)) := by
    rw [← dist_add_dist_eq_iff]
    apply le_antisymm _ (dist_triangle _ _ _)
    rw [hdist,← split]
    exact add_le_add
      (H.radial.nonexpansive H.region H.base (H.path.inside ha) (H.path.inside ht))
      (H.radial.nonexpansive H.region H.base (H.path.inside ht) (H.path.inside hl))
  exact (convex_hyperplane (axis e).isLinear (0:ℝ)).segment_subset ha0 hl0 eq.mem_segment

/-- An ordinary ray with negative initial side is crossed before every
    strictly later direction, for *any* choices of the two crossings. -/
theorem Sweep.ordered (H : Sweep P o c b u v r s F f) (hv : Corners P V)
    (he : ‖e‖ = 1) (h : Ordinary V o e) (hside : 0 < ⟪u+v,e⟫)
    (hleft : det2 e u ≤ 0) (hord : 0 < det2 e e')
    (ha : a ∈ timeSet) (ht : t ∈ timeSet) (ha0 : F (f a) = s' • e)
    (ht0 : F (f t) = l • e') (hl : 0 < l) : a < t := by
  let g := fun z => axis e (F (f z))
  have hg : ContinuousOn g timeSet := (axis e).continuous_of_finiteDimensional.comp_continuousOn
    (H.radial.along_geodesic H.region H.base H.path)
  have h0 : g 0 ≤ 0 := by
    unfold g
    rw [H.path.start,H.dirU,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (d_nonneg _ _ _) hleft
  have h1 : 0 < g t := by
    unfold g
    rw [ht0,map_smul,smul_eq_mul]
    exact mul_pos hl hord
  have h2 : g a = 0 := by
    unfold g
    rw [ha0,map_smul,axis_zero,smul_zero]
  by_contra! hta
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ht.1
    (hg.mono (Icc_subset_Icc_right ht.2)) (show 0 ∈ Icc (g 0) (g t) from ⟨h0,h1.le⟩)
  exact h1.ne' (H.no_excursion hv he h hside ⟨hw.1,hw.2.trans ht.2⟩ ht ha hw.2 hta ew h2)

#print axioms Sweep.no_excursion
#print axioms Sweep.ordered
end Piercing

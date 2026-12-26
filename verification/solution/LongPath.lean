import Geometry3
import ShortPath
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {P : Set Plane} {o v q c : Plane} {t a R r ρ : ℝ} {F : Plane → Plane}

theorem ray_dist (o v : Plane) (ha : 0 ≤ a) : dist o (o+a • v) = a*‖v‖ := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]

/-- At every point of the open prefix the image of the suffix is fixed.
    The segment may end at the boundary and q need not be visible. -/
theorem suffix_image (g : SimpleRegion P) (ho : o ∈ P) (hq : q ∈ P)
    (hq' : d P o (o+v) + d P (o+v) q = d P o q)
    (vis : Visible P o (o+v)) (len : d P o q = t*‖v‖)
    (hv : 0 < ‖v‖) (ha : a ∈ Ioo (0:ℝ) 1)
    (M : Plane → Plane) (rad : Radial P (o+a • v) M) :
    M q = (t-a) • v := by
  let x := o+a • v
  have hi : a ∈ timeSet := ⟨ha.1.le,ha.2.le⟩
  have hx : x ∈ segment ℝ o (o+v) := by
    simpa only [linePt,add_sub_cancel_left,x] using (line_between o (o+v) hi).mem_segment
  have xm := (visible_iff.mp vis) hx
  have pm : o+v ∈ P := by simpa using vis end_mem
  have vx := visible_iff.mpr (((convex_segment o (o+v)).segment_subset
    hx (right_mem_segment ℝ o (o+v))).trans (visible_iff.mp vis))
  have vo := visible_iff.mpr (((convex_segment o (o+v)).segment_subset
    (left_mem_segment ℝ o (o+v)) hx).trans (visible_iff.mp vis))
  have he : (o+v)-x = (1-a) • v := by unfold x;module
  have dx : dist x (o+v) = (1-a)*‖v‖ := by
    rw [dist_comm,dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ha.2)]
  have de := vo.eq_dist.trans (ray_dist o v ha.1.le)
  rw [vis.eq_dist,dist_comm o,dist_eq_norm,add_sub_cancel_left] at hq'
  have eq : d P x (o+v) + d P (o+v) q = d P x q := by
    rw [vx.eq_dist,dx]
    linarith only [hq',de,vx.eq_dist,dx,d_triangle g ho xm hq,d_triangle g xm pm hq]
  have hD : d P x q = (t-a)*‖v‖ := by
    rw [vx.eq_dist,dx] at eq
    linarith only [len,eq,hq']
  have hne := (dist_pos.mp (dx.symm ▸ mul_pos (sub_pos.mpr ha.2) hv :
    0 < dist x (o+v))).symm
  have step : Step P x q (o+v) := ⟨pm,hne,vx,eq⟩
  change M q = _
  rw [rad.along _ hq _ step]
  change d P x q • unitDir x (o+v) = _
  rw [hD,unitDir,he,dx,smul_smul,smul_smul]
  congr 1
  field_simp [hv.ne', (sub_pos.mpr ha.2).ne']

theorem long_interpolate (g : SimpleRegion P) (ho : o ∈ P) (hc : c ∈ P) (hq : q ∈ P)
    (ball : closedBall o R ⊆ P) (rad : Radial P o F) (hp : ‖v‖ ≤ R)
    (hv : 0 < ‖v‖) (ray : F q = t • v) (ht : 1 ≤ t) :
    t*d P c (o+v) ≤ (t-1)*d P c o + d P c q := by
  have h0 : 0 < t := by linarith
  have len : d P o q = t*‖v‖ := by
    rw [← rad.norm g ho hq,ray,norm_smul,Real.norm_eq_abs,abs_of_pos h0]
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv),inv_mul_cancel₀ hv.ne']
  have mul : ‖v‖ • u = v := smul_inv_smul₀ hv.ne' _
  have dir : F q = d P o q • u := by rw [ray,len,mul_smul,mul]
  have pre : ∀ b : ℝ, 0 ≤ b → b < ‖v‖ → o+b • u ∈ interior P := by
    intro b hb bl
    apply interior_maximal (ball_subset_closedBall.trans ball) isOpen_ball
    rw [mem_ball,dist_comm,ray_dist o u hb,hu,mul_one]
    exact bl.trans_le hp
  obtain ⟨pm,lp,split⟩ := rad.truncate g ho hq dir hv
    (by rw [len]; exact le_mul_of_one_le_left hv.le ht) pre
  rw [mul] at pm lp split
  have pv := chord ball (show dist o o ≤ R by rw [dist_self];exact hv.le.trans hp)
    (show dist o (o+v) ≤ R by rw [dist_comm,dist_eq_norm,add_sub_cancel_left];exact hp)
  let f := fun a : ℝ => o+a • v
  have mem (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : f a ∈ P := by
    simpa only [linePt,add_sub_cancel_left,f] using pv ha
  have ct : ContinuousOn (fun a => d P c (f a)) (Icc (0:ℝ) 1) :=
    (continuous_distance g hc).comp (show ContinuousOn f _ by unfold f;fun_prop) mem
  have cl := isClosed_Icc.isClosed_le ((continuousOn_const (c := t)).mul ct)
    (show ContinuousOn (fun a => (t-a)*d P c o + a*d P c q) (Icc (0:ℝ) 1) by fun_prop)
  have interior_bound : Ioo (0:ℝ) 1 ⊆ {a ∈ Icc (0:ℝ) 1 |
      t*d P c (f a) ≤ (t-a)*d P c o+a*d P c q} := by
    intro a ha
    have ha' : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le,ha.2.le⟩
    refine ⟨ha',?_⟩
    have xm := mem a ha'
    by_cases he : c = f a
    · rw [he,d_self xm,mul_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr (ha.2.le.trans ht)) (d_nonneg _ _ _))
        (mul_nonneg ha.1.le (d_nonneg _ _ _))
    obtain ⟨M,hM,_⟩ := radial_map g xm
    obtain ⟨w,hw⟩ := step_exists g xm hc he
    have L := hM.project g xm hc ho (norm_unit hw.ne) (hM.along _ hc _ hw)
    have U := hM.project g xm hc hq (norm_unit hw.ne) (hM.along _ hc _ hw)
    have vo : Visible P (f a) o := by
      apply Visible.symm
      have h := (line_between o (o+v) (show a ∈ timeSet from ha')).mem_segment
      rw [linePt,add_sub_cancel_left] at h
      exact visible_iff.mpr (((convex_segment o (o+v)).segment_subset
        (left_mem_segment ℝ o (o+v)) h).trans (visible_iff.mp pv))
    have eo : o-f a = (-a) • v := by unfold f;module
    rw [hM.direct ho vo,eo,real_inner_smul_right,d_symm P (f a)] at L
    rw [suffix_image g ho hq (by rw [lp];exact split) pv len hv ha M hM,
      real_inner_smul_right,d_symm P (f a)] at U
    linarith only [mul_le_mul_of_nonneg_left L (sub_nonneg.mpr (ha.2.le.trans ht)),
      mul_le_mul_of_nonneg_left U ha.1.le]
  have H := closure_minimal interior_bound cl
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at H
  simpa [f] using (H (right_mem_Icc.mpr zero_le_one)).2

theorem long_path (g : SimpleRegion P) (ho : o ∈ P) (hc : c ∈ P) (hq : q ∈ P)
    (ball : closedBall o R ⊆ P) (rad : Radial P o F) (hp : ‖v‖ ≤ R)
    (hv : 0 < ‖v‖) (ray : F q = t • v) (ht : 1 ≤ t) (hr : 0 ≤ r)
    (loss : d P c o-r ≤ ρ) (margin : d P c q-r ≤ (1-t)*ρ) :
    o+v ∈ geoDisk P c r := by
  have ip := long_interpolate g ho hc hq ball rad hp hv ray ht
  refine (disk_iff g hc hr).mpr ⟨ball ?_,?_⟩
  · rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  apply le_of_mul_le_mul_left _ (show 0 < t by linarith)
  linarith only [ip,margin,mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr ht)]

#print axioms suffix_image
#print axioms long_interpolate
#print axioms long_path
end Piercing.Simplified

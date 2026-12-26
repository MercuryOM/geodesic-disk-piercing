import GapScalar
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Cap
open Piercing.Basis
variable {m u v : Plane} {x y z t : ℝ}
def vec (m : Plane) (x y : ℝ) := x • m + y • turn m

theorem dot (hm : ‖m‖ = 1) (x y z t : ℝ) :
    ⟪vec m x y,vec m z t⟫ = x*z+y*t := by
  simp only [vec,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_turn,hm,real_inner_comm m (turn m),dot_turn,det_same]
  ring

theorem det (hm : ‖m‖ = 1) (x y z t : ℝ) :
    det2 (vec m x y) (vec m z t) = x*t-y*z := by
  have h : det2 m (turn m) = 1 := by
    rw [← dot_turn,real_inner_self_eq_norm_sq,norm_turn,hm];norm_num
  unfold vec
  rw [det_mix,det_flip _ m,det_flip _ (turn m),det_mix,det_mix,det_same,det_same,
    det_flip (turn m) m,h]
  ring

theorem unit (hm : ‖m‖ = 1) (h : x^2+y^2 = 1) : ‖vec m x y‖ = 1 := by
  have hh : ‖vec m x y‖^2 = 1 := (norm_pair hm x y).trans h
  nlinarith only [hh,norm_nonneg (vec m x y)]

theorem decomp (hm : ‖m‖ = 1) (u : Plane) : u = vec m ⟪u,m⟫ (det2 m u) := by
  have h : ⟪u,vec m ⟪u,m⟫ (det2 m u)⟫ = ⟪u,m⟫^2+(det2 m u)^2 := by
    rw [vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,dot_turn];ring
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have a := dot_frame u u hm
  rw [real_inner_self_eq_norm_sq] at a
  have b := norm_sub_sq_real u (vec m ⟪u,m⟫ (det2 m u))
  rw [h,show ‖vec m ⟪u,m⟫ (det2 m u)‖^2 = _ from norm_pair hm _ _] at b
  nlinarith only [a,b]

theorem axes (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : 0 < det2 u v)
    (hk : gapK u v < 1/3) :
    ‖midRay u v‖ = 1 ∧
    u = vec (midRay u v) (-gapK u v) (Real.sqrt (1-gapK u v^2)) ∧
    v = vec (midRay u v) (-gapK u v) (-Real.sqrt (1-gapK u v^2)) := by
  obtain ⟨h0,_,hdet⟩ := gap_values hu hv hd hk
  have hn : u+v ≠ 0 := by intro h; simp [gapK,h] at h0
  have hm := mid_unit hn
  obtain ⟨a,b⟩ := mid_dot hu hv hn
  have he : (2*gapK u v) • midRay u v = -(u+v) := by
    rw [gapK,midRay,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _
  have du : det2 (midRay u v) u = Real.sqrt (1-gapK u v^2) := by
    apply mul_left_cancel₀ (show 2*gapK u v ≠ 0 by positivity)
    rw [← det_smul_l,he,dnegL,det_flip,neg_neg,← hdet]
    change axis u (u+v) = _
    rw [map_add]
    change det2 u u + det2 u v = _
    rw [det_same,zero_add]
  have dv : det2 (midRay u v) v = -Real.sqrt (1-gapK u v^2) := by
    apply mul_left_cancel₀ (show 2*gapK u v ≠ 0 by positivity)
    rw [← det_smul_l,he,dnegL,det_flip,neg_neg,mul_neg,← hdet]
    change axis v (u+v) = _
    rw [map_add]
    change det2 v u + det2 v v = _
    rw [det_same,add_zero,det_flip]
  exact ⟨hm,by simpa only [du,show ⟪u,midRay u v⟫ = -gapK u v by linarith] using decomp hm u,
    by simpa only [dv,show ⟪v,midRay u v⟫ = -gapK u v by linarith] using decomp hm v⟩

end Piercing.Cap

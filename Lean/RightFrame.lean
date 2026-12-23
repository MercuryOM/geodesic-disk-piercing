import RightProbe
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}

noncomputable def X (m u : Plane) := ⟪u,m⟫
noncomputable def Y (m : Plane) (σ : ℝ) (u : Plane) := σ*det2 m u

theorem unit_xy (hm : ‖m‖ = 1) (hσ : |σ| = 1) (hu : ‖u‖ = 1) :
    X m u ^2+Y m σ u ^2 = 1 := by
  rw [X,Y,mul_pow,← sq_abs σ,hσ,one_pow,one_mul,add_comm,unit_lagrange hu hm]

theorem dot (hm : ‖m‖ = 1) (hσ : |σ| = 1) (u v : Plane) :
    ⟪u,v⟫ = X m u*X m v+Y m σ u*Y m σ v := by
  have ss : σ^2 = 1 := by rw [← sq_abs,hσ,one_pow]
  rw [X,X,Y,Y,dot_frame u v hm]
  linear_combination -det2 m u*det2 m v*ss

theorem det (hm : ‖m‖ = 1) (σ : ℝ) (u v : Plane) :
    σ*det2 u v = X m u*Y m σ v-Y m σ u*X m v := by
  have h : det2 u v*⟪m,m⟫ = ⟪u,m⟫*det2 m v-⟪v,m⟫*det2 m u := by
    simp only [dot_xy,det2];ring
  rw [real_inner_self_eq_norm_sq,hm,one_pow,mul_one] at h
  rw [X,X,Y,Y,h];ring

theorem order_ray (hm : ‖m‖ = 1) (hf : InFan u (-m) e) (up : 0 < Y m σ e) :
    0 < Y m σ u ∧ X m e*Y m σ u ≤ Y m σ e*X m u := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  unfold Y at *
  rw [det_mix,dnegR,det_same,neg_zero,mul_zero,add_zero,mul_left_comm] at up
  have pos := pos_of_mul_pos_right up ha
  unfold X
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_neg_left,
    real_inner_self_eq_norm_sq,hm,det_mix,dnegR,det_same]
  exact ⟨pos,by linarith only [mul_nonneg hb pos.le]⟩

theorem between (hm : ‖m‖ = 1) (hσ : |σ| = 1) (hu : ‖u‖ = 1) (hj : ‖j‖ = 1)
    (up : 0 < Y m σ u) (cp : 0 ≤ X m j) (sp : 0 ≤ Y m σ j) (h : X m j < X m u) :
    Between u (-m) j := by
  have g : Y m σ u < Y m σ j := by
    nlinarith only [unit_xy hm hσ hu,unit_xy hm hσ hj,cp,sp,h,up]
  have y := up.trans g
  have l : 0 < σ*det2 u (-m) := by rw [dnegR,← det_flip];exact up
  have r : 0 < σ*det2 j (-m) := by rw [dnegR,← det_flip];exact y
  have d : 0 < σ*det2 u j := by
    rw [det hm]
    linarith only [mul_lt_mul_of_pos_right h y,mul_le_mul_of_nonneg_left g.le cp]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with w|w
  · left;rw [w,one_mul] at l r d;exact ⟨l,d,r⟩
  right;rw [w,neg_one_mul] at l r d
  rw [det_flip (-m) u,det_flip (-m) j,det_flip j u]
  exact ⟨l,r,d⟩

#print axioms between
end Piercing.Right

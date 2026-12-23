import EdgeValue
open Set
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o e u v j : Plane} {ρ B c L m Z : ℝ}

theorem side_fan (hu : ‖u‖ = 1) (hj : ‖j‖ = 1)
    (huv : ⟪u,v⟫ ≤ 0) (side : InFan (-u) v j) (W : Mid.Wing u v e c L m)
    (hc : 1/2 ≤ c) :
    InFan e v j ∧ ⟪e,j⟫ ≤ c ∧ ⟪(2*c) • e+u,j⟫ ≤ 2*c^2-1 := by
  have duv : det2 e v ≠ 0 := left_ne_zero_of_mul W.transverse.ne
  obtain ⟨a,b,ha,hb,he⟩ := W.fan
  have pa : 0 < a := ha.lt_of_ne (by
    intro h
    rw [← h,zero_smul,zero_add] at he
    have hh : e = -(b • v) := by rw [← he,neg_neg]
    exact duv (by rw [hh,dnegL,det_smul_l,det_same,mul_zero,neg_zero]))
  have neg : InFan e v (-u) := by
    refine ⟨a⁻¹,b/a,by positivity,div_nonneg hb pa.le,?_⟩
    apply smul_right_injective Plane pa.ne'
    dsimp only
    rw [smul_add,smul_inv_smul₀ pa.ne',smul_smul,mul_div_cancel₀ _ pa.ne']
    have hh : e = -(a • u + b • v) := by rw [← he,neg_neg]
    rw [hh];module
  refine ⟨neg.nest (InFan.right _ _) side,?_⟩
  obtain ⟨d,f,hd,hf,ex⟩ := side
  have x : 0 ≤ -⟪j,u⟫ := by
    rw [ex,inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_neg_left,
      real_inner_self_eq_norm_sq,hu,real_inner_comm u v]
    linarith only [hd,mul_nonpos_of_nonneg_of_nonpos hf huv]
  have x1 : -⟪j,u⟫ ≤ 1 := by
    have h := real_inner_le_norm (-j) u
    rwa [norm_neg,hj,hu,mul_one,inner_neg_left] at h
  have y := unit_lagrange W.unit hu
  rw [real_inner_comm u e,W.near,neg_sq] at y
  have z := unit_lagrange hj hu
  have sign : det2 u e*det2 u j ≤ 0 := by
    have h := det_mix u u v a b
    rw [← he,dnegR,det_same,mul_zero,zero_add] at h
    rw [ex,det_mix,dnegR,det_same,neg_zero,mul_zero,zero_add,← neg_neg (det2 u e),h]
    linarith only [mul_nonneg (mul_nonneg hb hf) (sq_nonneg (det2 u v))]
  obtain ⟨h1,h2⟩ := side_estimate hc x x1 y (by rwa [neg_sq]) sign
  rw [inner_add_left,real_inner_smul_left,dot_frame e j hu,real_inner_comm u e,W.near,
    real_inner_comm j u]
  constructor <;> linarith only [h1,h2]

theorem side_guard (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hj : ‖j‖ = 1)
    (huv : ⟪u,v⟫ ≤ 0) (side : InFan (-u) v j) (W : Mid.Wing u v e c L m)
    (hc : 1/2 ≤ c) (cut : CutRay P o j Z) (cost : Z*c^2 ≤ ρ) :
    Guard P o e v ρ c := by
  obtain ⟨fan,_,h2⟩ := side_fan hu hj huv side W hc
  refine ⟨j,(2*c) • e+u,hj,fan,.inr (left_ne_zero_of_mul W.transverse.ne),?_,?_,
    cut.bound (L := 2*c^2) (by linarith) (by positivity) ?_⟩
  · have a := norm_add_sq_real ((2*c) • e) u
    rw [Grid.norm_axis W.unit,hu,real_inner_smul_left,real_inner_comm u e,W.near] at a
    nlinarith only [a]
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,W.unit,W.near];linarith
  have h := real_inner_le_norm v j
  rw [hv,hj,mul_one] at h
  rw [inner_add_left]
  linarith only [h,h2]

#print axioms side_guard
end Piercing.Long

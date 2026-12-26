import Branches
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {u v x : Plane}
theorem gap_projection {k : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ‖x‖ = 1) (hk : gapK u v = k) (hf : InFan u v (-x)) :
    k ≤ -⟪x,u⟫ ∨ k ≤ -⟪x,v⟫ := by
  obtain ⟨a,b,ha,hb,f⟩ := hf
  have h1 : (a+b)*k ≤ 1 := by
    by_cases h0 : u+v = 0
    · rw [← hk,gapK,h0,norm_zero];norm_num
    obtain ⟨h2,h3⟩ := mid_dot hu hv h0
    have t := real_inner_le_norm (-x) (-midRay u v)
    rw [norm_neg,norm_neg,hx,mid_unit h0,f,inner_add_left,real_inner_smul_left,
      real_inner_smul_left,inner_neg_right,inner_neg_right,h2,h3,hk] at t
    linarith
  have eq := congrArg (fun y => ⟪x,y⟫) f
  change ⟪x,-x⟫ = ⟪x,a • u+b • v⟫ at eq
  rw [inner_neg_right,real_inner_self_eq_norm_sq,hx,inner_add_right,real_inner_smul_right,
    real_inner_smul_right] at eq
  by_contra! hn
  rcases ha.eq_or_lt with rfl|ha'
  · have hb' : 0 < b := hb.lt_of_ne (by intro h;rw [← h] at eq;linarith)
    linarith only [eq,h1,mul_lt_mul_of_pos_left hn.2 hb']
  linarith only [eq,h1,mul_lt_mul_of_pos_left hn.1 ha',mul_le_mul_of_nonneg_left hn.2.le hb]


#print axioms gap_projection
end Piercing.Mid


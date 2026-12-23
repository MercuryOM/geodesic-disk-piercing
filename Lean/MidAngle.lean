import MidScalar
open Set
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {u v x e : Plane}

theorem turn_sign (f : InFan x v e) : det2 e x*det2 e v ≤ 0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := f
  rw [det_flip _ x,det_flip _ v,det_mix,det_mix,det_same,det_same,det_flip v x]
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (det2 x v))]

theorem monotone {h m a : ℝ} (_hm : -1 < m) (hm0 : m ≤ 0) (h1 : m ≤ h)
    (ha : 0 ≤ a) (hu : h ≤ a) (ha1 : a ≤ 1) :
    m*a+Real.sqrt (1-m^2)*Real.sqrt (1-a^2) ≤
      h*a+Real.sqrt (1-h^2)*Real.sqrt (1-a^2) := by
  rcases le_total h 0 with le|le
  · exact add_le_add (mul_le_mul_of_nonneg_right h1 ha)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith only [h1,le]))
        (Real.sqrt_nonneg _))
  have h0 : 0 ≤ 1-h^2 := by nlinarith only [le,hu,ha1]
  have q : 1-h^2 ≤ Real.sqrt (1-h^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt h0]
    linarith only [mul_nonneg h0 (sq_nonneg h)]
  have sub (z : ℝ) : Real.sqrt (1-z^2) ≤ 1 :=
    (Real.sqrt_le_iff).mpr ⟨zero_le_one,by linarith only [sq_nonneg z]⟩
  linarith only [mul_nonpos_of_nonpos_of_nonneg hm0 ha,
    mul_le_mul_of_nonneg_right (sub m) (Real.sqrt_nonneg (1-a^2)),
    mul_le_mul_of_nonneg_right q (Real.sqrt_nonneg (1-a^2)),
    mul_le_mul_of_nonneg_left (sub a) (sq_nonneg h),mul_le_mul_of_nonneg_left hu le]

theorem projected {m : ℝ} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1)
    (hf : InFan x v e) (hm : -1 < m) (hm0 : m ≤ 0) (h : m ≤ -⟪v,e⟫)
    (hp : 0 ≤ ⟪x,e⟫) (hl : -⟪v,e⟫ ≤ ⟪x,e⟫) :
    m*⟪x,e⟫ + Real.sqrt (1-m^2)*Real.sqrt (1-⟪x,e⟫^2) ≤ -⟪x,v⟫ := by
  have hu := real_inner_le_norm x e
  rw [hx,he,mul_one] at hu
  refine (monotone hm hm0 h hp hl hu).trans ?_
  rw [neg_sq,← eq_sub_of_add_eq (unit_lagrange hv he),
    ← eq_sub_of_add_eq (unit_lagrange hx he),Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,
    ← abs_mul,mul_comm (det2 e v),abs_of_nonpos (turn_sign hf),dot_frame x v he]
  linarith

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

#print axioms projected
#print axioms gap_projection
end Piercing.Mid


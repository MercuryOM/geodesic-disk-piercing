import StripPoint
open Set
open scoped RealInnerProductSpace
namespace Piercing.Strip

variable {R C S s V W : ℝ}

structure Upright (R C S s : ℝ) : Prop where
  range : 2 ≤ s ∧ s ≤ 2.1 ∧ s < R ∧ R ≤ 2*s
  size : s = 2 ∨ (3.8 < R ∧ s = 2.1)
  lens : 1+(s^2-1)*(1-C)*5/18 ≤ s*S
  guard : ∃ V W : ℝ, V^2+W^2 = 1 ∧ s*W = 1 ∧ R*((1-V)*C+W*S) ≤ 2

theorem cost (unit : C^2+S^2 = 1) (norm : V^2+W^2 = 1)
    (b : R^2*(2-2*V) ≤ 4) : R*((1-V)*C+W*S) ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  have h : ((1-V)*C+W*S)^2 ≤ 2-2*V := by
    have e : (1-V)^2+W^2 = 2-2*V := by linarith only [norm]
    linarith only [sq_nonneg ((1-V)*S-W*C),congrArg (fun y => ((1-V)^2+W^2)*y) unit,e]
  rw [mul_pow]
  linarith only [b,mul_le_mul_of_nonneg_left h (sq_nonneg R)]

set_option maxHeartbeats 1000000 in
theorem upright (rp : 0 < R) (rh : R ≤ 4) (cp : 0 ≤ C) (sp : 0 ≤ S) (unit : C^2+S^2 = 1)
    (a : 4 < R*(1+3*C)) (b : 1.8 ≤ R*(1-C)) : ∃ s, Upright R C S s := by
  have r : 2.35 < R := by linarith only [a,b]
  have c : C ≤ 0.55 := by
    apply le_of_mul_le_mul_left _ rp
    linarith only [rh,b]
  have h : 1-0.30*C ≤ S := by
    apply le_of_sq_le_sq _ sp
    nlinarith only [unit,cp,c]
  rcases le_or_gt R 3.8 with l|l
  · let V := Real.sqrt (3/4)
    have hv : V^2 = 3/4 := Real.sq_sqrt (by norm_num)
    have vp : 0 ≤ V := Real.sqrt_nonneg _
    have norm : V^2+(1/2:ℝ)^2=1 := by linarith
    have bd : 0.866 ≤ V := by nlinarith only [hv,vp]
    refine ⟨2,⟨by norm_num,by norm_num,by linarith,by linarith⟩,.inl rfl,
      by linarith only [h,cp],V,1/2,norm,by norm_num,cost unit norm ?_⟩
    linarith only [pow_le_pow_left₀ rp.le l 2,
      mul_le_mul_of_nonneg_left bd (sq_nonneg R)]
  let V := Real.sqrt (1-(1/2.1)^2)
  have hv : V^2 = 1-(1/2.1)^2 := Real.sq_sqrt (by norm_num)
  have vp : 0 ≤ V := Real.sqrt_nonneg _
  have norm : V^2+(1/2.1:ℝ)^2=1 := by linarith
  have bd : 0.879 ≤ V := by nlinarith only [hv,vp]
  refine ⟨2.1,⟨by norm_num,by norm_num,by linarith,by linarith⟩,.inr ⟨l,rfl⟩,
    by linarith only [h,cp],V,1/2.1,norm,by norm_num,cost unit norm ?_⟩
  linarith only [pow_le_pow_left₀ rp.le rh 2,
    mul_le_mul_of_nonneg_left bd (sq_nonneg R)]

#print axioms upright
end Piercing.Strip


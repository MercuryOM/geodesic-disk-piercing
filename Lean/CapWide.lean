import CapShape
noncomputable section
namespace Piercing.Cap

def cutoff := Real.sqrt (2-Real.sqrt 3)/2

theorem cut_sq : cutoff^2 = (2-Real.sqrt 3)/4 := by
  have h : Real.sqrt 3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [cutoff,div_pow,Real.sq_sqrt (by linarith)]
  norm_num

theorem cutoff_bounds : 0.258819 < cutoff ∧ cutoff < 0.258820 := by
  have h : 0 ≤ cutoff := by unfold cutoff;positivity
  have s := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have a : 1.7320508 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have b : Real.sqrt 3 < 1.7320509 := by nlinarith
  constructor <;> nlinarith only [a,b,h,cut_sq]

variable {k : ℝ}

theorem cut_angle (lo : cutoff ≤ k) (hi : k < 1/3) : 1 ≤ 16*k^2*(1-k^2) := by
  have z := cutoff_bounds
  have hp : 0 ≤ cutoff := by linarith
  have h := pow_le_pow_left₀ hp lo 2
  have h0 : 0 ≤ 1-k^2-cutoff^2 := by nlinarith
  have eq : 16*cutoff^2*(1-cutoff^2) = 1 := by
    rw [cut_sq]
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  linarith only [eq,mul_nonneg (sub_nonneg.mpr h) h0]

theorem wide_shape (lo : cutoff ≤ k) (hi : k < 1/3) :
    Shape k (1/2) (Real.sqrt 3/2) (1/cutoff) := by
  have h := cutoff_bounds
  have hp : 0 < cutoff := by linarith
  have hk : 0 < k := hp.trans_le lo
  let y := Real.sqrt (1-k^2)
  have yy : y^2 = 1-k^2 := Real.sq_sqrt (by nlinarith)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ss := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hs := Real.sqrt_nonneg 3
  refine ⟨by linarith,hi,le_rfl,by norm_num,by positivity,by linarith only [ss],?_,?_,?_⟩
  · change (1/2:ℝ)*(1-2*k^2)-Real.sqrt 3/2*(2*k*y) ≤ _
    have h1 : 1-2*k^2 ≤ Real.sqrt 3*(2*k*y) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,ss,mul_pow,yy]
      linarith only [cut_angle lo hi]
    linarith only [h1]
  · have h1 : y ≤ (2+Real.sqrt 3)*cutoff := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,cut_sq,yy]
      have e : (2+Real.sqrt 3)^2*((2-Real.sqrt 3)/4) = 1-cutoff^2 := by
        rw [cut_sq]
        linear_combination -(2+Real.sqrt 3)/4*ss
      linarith only [e,cut_sq,pow_le_pow_left₀ hp.le lo 2]
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp]
    change 1/2*y-Real.sqrt 3/2*k ≤ _
    linarith only [h1,mul_le_mul_of_nonneg_left lo hs]
  · rw [le_div_iff₀ hp];linarith

#print axioms wide_shape
end Piercing.Cap

import CapPairF
noncomputable section
namespace Piercing.Cap

structure Shape (k c t r : ℝ) : Prop where
  lo : 1/4 ≤ k
  hi : k < 1/3
  low : c = 0.4
  high : c ≤ 0.53
  tp : 0 < t
  norm : c^2+t^2 = 1
  far : c*(1-2*k^2)-t*(2*k*Real.sqrt (1-k^2)) ≤ 0
  cost : (c*Real.sqrt (1-k^2)-t*k)*r ≤ 1
  rad : 3 ≤ r

variable {k c t r : ℝ}

theorem Shape.build (s : Shape k c t r) :
    ∃ y A X, y = Real.sqrt (1-k^2) ∧ Pair k y c t A X ∧ X*r ≤ 1 := by
  let y := Real.sqrt (1-k^2)
  have hk : 0 < k := by linarith only [s.lo]
  have hc : 0 < c := by linarith only [s.low]
  have ht := s.tp
  have h : 0 < 1-k^2 := by nlinarith only [s.hi,hk]
  have hy : 0 < y := Real.sqrt_pos.mpr h
  have yy : y^2 = 1-k^2 := Real.sq_sqrt h.le
  have hy1 : 0.94 < y := by nlinarith only [s.hi,hk,yy,hy]
  have ht1 : t ≤ 1 := by nlinarith only [s.norm,sq_nonneg c]
  have h0 : 0 < c*y-t*k := by
    linarith only [mul_le_mul (le_of_eq s.low.symm) hy1.le (by norm_num) hc.le,
      mul_le_mul ht1 s.hi.le hk.le (by norm_num : (0:ℝ) ≤ 1),s.hi,
      mul_le_mul_of_nonneg_right ht1 hk.le]
  refine ⟨y,k*c+y*t,c*y-t*k,rfl,⟨hk,hy,by positivity,h0,ht,s.low,by linarith [s.high],
    ?_,?_,?_,?_,?_,?_⟩,s.cost⟩
  · linear_combination c*yy
  · linear_combination t*yy
  · linear_combination k*s.norm
  · linear_combination (c^2+t^2)*yy+s.norm
  · have hfar : c*(1-2*k^2)-t*(2*k*y) ≤ 0 := s.far
    linarith only [hfar,congrArg (fun a => c*a) yy]
  · have hl : 2*c^2 ≤ 1 := by nlinarith only [s.high,hc]
    linarith only [mul_le_mul_of_nonneg_right hl hy.le,mul_pos hc (mul_pos ht hk)]

end Piercing.Cap

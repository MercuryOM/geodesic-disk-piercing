import CapPair
noncomputable section
namespace Piercing.Cap

structure Shape (k c t r : ℝ) : Prop where
  lo : 1/4 ≤ k
  hi : k < 1/3
  low : 1/2 ≤ c
  high : c ≤ 0.53
  tp : 0 < t
  norm : c^2+t^2 = 1
  far : c*(1-2*k^2)-t*(2*k*Real.sqrt (1-k^2)) ≤ 2*c-1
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
  have hy1 : 2/3 < y := by nlinarith only [s.hi,hk,yy,hy]
  have ht1 : t ≤ 1 := by nlinarith only [s.norm,sq_nonneg c]
  have h0 : 0 < c*y-t*k := by
    linarith only [mul_le_mul s.low hy1.le (by norm_num) hc.le,
      mul_le_mul ht1 s.hi.le hk.le (by norm_num : (0:ℝ) ≤ 1),s.hi,
      mul_le_mul_of_nonneg_right ht1 hk.le]
  refine ⟨y,k*c+y*t,c*y-t*k,rfl,⟨hk,hy,by positivity,h0,ht,s.low,by linarith [s.high],
    ?_,?_,?_,?_,?_,?_⟩,s.cost⟩
  · linear_combination c*yy
  · linear_combination t*yy
  · linear_combination k*s.norm
  · linear_combination (c^2+t^2)*yy+s.norm
  · have hfar : c*(1-2*k^2)-t*(2*k*y) ≤ 2*c-1 := s.far
    linarith only [hfar,congrArg (fun a => c*a) yy]
  · have hl : 2*c^2 ≤ 1 := by nlinarith only [s.high,hc]
    linarith only [mul_le_mul_of_nonneg_right hl hy.le,mul_pos hc (mul_pos ht hk)]

theorem short_shape (lo : 1/4 ≤ k) (hi : k < 1/3) :
    Shape k 0.522 (Real.sqrt (1-0.522^2)) 3.4 := by
  let t := Real.sqrt (1-0.522^2)
  let y := Real.sqrt (1-k^2)
  have hk : 0 < k := by linarith
  have tt : t^2 = 1-0.522^2 := Real.sq_sqrt (by norm_num)
  have ht : 0 < t := Real.sqrt_pos.mpr (by norm_num)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have yy : y^2 = 1-k^2 := Real.sq_sqrt (by nlinarith)
  have yt : y ≤ 0.96825 := by nlinarith only [yy,lo]
  have kt : 0.24206 ≤ k*y := by
    apply le_of_sq_le_sq _ (mul_nonneg hk.le hy)
    rw [mul_pow,yy]
    have a : 1/16 ≤ k^2 := by nlinarith only [lo]
    have b : 0 ≤ 15/16-k^2 := by nlinarith only [hk,hi]
    linarith only [mul_nonneg (sub_nonneg.mpr a) b]
  have tl : 0.8529 ≤ t := by nlinarith only [tt,ht]
  refine ⟨lo,hi,by norm_num,by norm_num,ht,?_,?_,?_,by norm_num⟩
  · change 0.522^2+t^2 = 1
    linarith
  · change 0.522*(1-2*k^2)-t*(2*k*y) ≤ _
    linarith only [mul_le_mul tl kt (by norm_num) ht.le,show 1/16 ≤ k^2 by nlinarith only [lo]]
  · change (0.522*y-t*k)*3.4 ≤ 1
    linarith only [yt,mul_le_mul tl lo (by norm_num) ht.le]

end Piercing.Cap

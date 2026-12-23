import RadiusTest
namespace Piercing
variable {k d a b c t r : ℝ}

theorem KTest.range (lo : d ≤ k) (hi : k < 1/3)
    (h : 0 ≤ d ∧ 0 ≤ a ∧ a^2 ≤ 1-d^2 ∧ 0 ≤ b ∧ 1-d^2 ≤ b^2 ∧
      1/2 ≤ c ∧ c ≤ 1 ∧ 0 ≤ t ∧ t^2 ≤ 1-c^2 ∧
      c*(1-2*d^2)-t*(2*d*a) ≤ 2*c-1 ∧ 0 ≤ r ∧ r*(c*b-t*d) ≤ 1) : KTest k r := by
  obtain ⟨hd,ha,ha',hb,hb',hc,hc',ht,ht',hf,hr,hr'⟩ := h
  let y := Real.sqrt (1-k^2)
  let s := Real.sqrt (1-c^2)
  have hk := hd.trans lo
  have kk := pow_le_pow_left₀ hd lo 2
  have hc0 : 0 ≤ c := by linarith
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have yy : y^2=1-k^2 := Real.sq_sqrt (by nlinarith only [hk,hi])
  have ss : s^2=1-c^2 := Real.sq_sqrt (by linarith only [ht',sq_nonneg t])
  have ys : y ≤ b := by nlinarith only [yy,kk,hb',hb]
  have yl : 2/3 ≤ y := by nlinarith only [yy,hk,hi,y0]
  have sl : t ≤ s := by nlinarith only [ss,ht',s0]
  have su : s ≤ 1 := by nlinarith only [ss,sq_nonneg c]
  have dya : d*a ≤ k*y := by
    apply le_of_sq_le_sq _ (mul_nonneg hk y0)
    rw [mul_pow,mul_pow,yy]
    have hn : 0 ≤ 1-k^2-d^2 := by nlinarith only [hk,hi,kk]
    linarith only [mul_nonneg (sub_nonneg.mpr kk) hn,mul_le_mul_of_nonneg_left ha' (sq_nonneg d)]
  refine ⟨c,s,hc,hc',s0,by linarith only [ss],?_,?_⟩
  · change c*(1-2*k^2)-s*(2*k*y) ≤ 2*c-1
    linarith only [hf,mul_le_mul_of_nonneg_left kk hc0,
      mul_le_mul sl dya (mul_nonneg hd ha) s0]
  have low : 0 ≤ c*y-s*k := by
    linarith only [mul_le_mul hc yl (by norm_num) hc0,
      mul_le_mul su hi.le hk (by norm_num : (0:ℝ) ≤ 1)]
  change r*|c*y-s*k| ≤ 1
  rw [abs_of_nonneg low]
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left ys hc0) (mul_le_mul sl lo hd s0)) hr).trans hr'

end Piercing

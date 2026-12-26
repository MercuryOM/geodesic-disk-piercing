import Bridge
open Set
open scoped RealInnerProductSpace
namespace Piercing.Simplified
structure LRow (R : Layout) : Prop where
  near : AllEdges R.R R.p
  far : R.DirectionsOK
  flags : R.R.tri = false ∧ R.R.ext = true
  range : 0 ≤ R.R.L ∧ R.R.L ≤ R.R.H ∧ R.R.H ≤ 0.44
  safe : 0 ≤ R.R.T ∧ R.R.T^2 ≤ 1-R.R.H^2 ∧ R.R.L ≤ R.R.T^2-R.R.H^2
  ratio : R.R.A = 1/(1-R.R.H)
  radius : 1 ≤ R.B ∧ R.B ≤ 16 ∧ 1.001*R.R.A ≤ R.B
  span : R.B = 25/(11*(1-R.R.L)) ∧ 2 < R.B*(1-R.R.H)
  upX : 0 ≤ R.upperX ∧ 1 ≤ R.R.H^2+R.upperX^2 ∧ R.R.H^2+R.upperX^2 ≤ 1.001^2
  upY : 0 ≤ R.b0 ∧ 0 ≤ R.upperY ∧ 1 ≤ R.b0^2+R.upperY^2 ∧ R.b0^2+R.upperY^2 ≤ 1.001^2
  sites : ∀ i, (R.p i).1^2+(R.p i).2^2 ≤ R.B^2

variable {a b x y H U z : ℝ}

theorem x_normal (h : 0 ≤ H) (hh : H ≤ 0.44) (ha : -H ≤ a)
    (hx : x ≤ -H) (n : a^2+b^2 = 1) (e : x^2+y^2=1)
    (hu : 0 ≤ U) (uu : 1 ≤ H^2+U^2) : a*x+b*y ≤ -H*x+U*|y| := by
  let T := Real.sqrt (1-H^2)
  have tp : 0 < T := Real.sqrt_pos.mpr (by nlinarith)
  have ts : T^2 = 1-H^2 := Real.sq_sqrt (by nlinarith)
  have tu : T ≤ U := by nlinarith
  have by' : T*(|b|-T) ≤ H*(a+H) := by
    linarith only [sq_nonneg (a+H),sq_nonneg (|b|-T),n,sq_abs b,ts]
  have yb : |y| ≤ T := by
    apply le_of_sq_le_sq _ tp.le
    rw [sq_abs];nlinarith
  have cost : H*|y| ≤ T*(-x) := by
    linarith only [mul_le_mul_of_nonneg_left yb h,mul_le_mul_of_nonneg_left hx tp.le]
  have m : (|b|-T)*|y| ≤ (a+H)*(-x) := by
    apply le_of_mul_le_mul_left _ tp
    linarith only [mul_le_mul_of_nonneg_right by' (abs_nonneg y),
      mul_le_mul_of_nonneg_left cost (by linarith : 0 ≤ a+H)]
  have low := le_abs_self (b*y)
  rw [abs_mul] at low
  linarith only [m,low,mul_le_mul_of_nonneg_right tu (abs_nonneg y)]

theorem y_normal (h : 0 ≤ H) (ha : H ≤ a) (hx : x ≤ 0) (n : b^2+a^2 = 1)
    (hu : 0 ≤ U) (uu : 1 ≤ H^2+U^2) : b*y+a*x ≤ U*|y|+H*x := by
  have lb : |b| ≤ U := by
    apply le_of_sq_le_sq _ hu
    rw [sq_abs];linarith only [uu,n,pow_le_pow_left₀ h ha 2]
  have low := le_abs_self (b*y)
  rw [abs_mul] at low
  linarith only [low,mul_le_mul_of_nonneg_right lb (abs_nonneg y),mul_le_mul_of_nonpos_right ha hx]

theorem norm_limit (h : a^2+b^2 ≤ 1.001^2) (e : x^2+y^2=1) :
    a*x+b*y ≤ 1.001 := by
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [h,congrArg (fun z => (a^2+b^2)*z) e,sq_nonneg (a*y-b*x)]

theorem same_sector (ha : |a| ≤ H) (hs : 0 ≤ b) (h : a^2+b^2=1)
    (e : x^2+y^2=1) (hx : H ≤ x) : 0 ≤ b*x-a*y := by
  have lo := (abs_nonneg a).trans (ha.trans hx)
  have k := pow_le_pow_left₀ (abs_nonneg a) (ha.trans hx) 2
  rw [sq_abs] at k
  apply sub_nonneg.mpr
  apply le_of_sq_le_sq _ (mul_nonneg hs lo)
  rw [mul_pow,mul_pow]
  linarith only [k,congrArg (fun z => x^2*z) h,congrArg (fun z => a^2*z) e]

#print axioms x_normal
#print axioms y_normal
#print axioms same_sector
end Piercing.Simplified

import RightAim
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
variable {R C S x y c f h k X Y A D a b z d s : ℝ}

theorem fold (e : c^2+f^2 = 1) (cp : 0 ≤ c) (fp : 0 < f)
    (n : a^2+b^2 = 1) (g : c < c*a+f*b) (t : c*Y ≤ f*X) :
    ∃ A L : ℝ, A^2+L^2 = 1 ∧ 0 ≤ A ∧ 0 < L ∧ c*L ≤ f*A ∧
      c*A+f*L = c*a+f*b ∧ a*X+b*Y ≤ A*X+L*Y := by
  let h := c*a+f*b
  let k := |f*a-c*b|
  have kn : 0 ≤ k := abs_nonneg _
  have hg : c < h := g
  have p : h^2+k^2 = 1 := by
    unfold h k
    rw [sq_abs]
    linear_combination (a^2+b^2)*e+n
  have kf : k < f := by nlinarith only [p,e,cp,hg,fp]
  refine ⟨c*h+f*k,f*h-c*k,?_,add_nonneg (mul_nonneg cp (cp.trans hg.le))
    (mul_nonneg fp.le kn),?_,?_,?_,?_⟩
  · linear_combination (h^2+k^2)*e+p
  · linarith only [mul_lt_mul_of_pos_left hg fp,mul_le_mul_of_nonneg_left kf.le cp]
  · linarith only [mul_nonneg (sq_nonneg c) kn,mul_nonneg (sq_nonneg f) kn]
  · change _ = h
    linear_combination h*e
  have l := mul_le_mul_of_nonneg_right (le_abs_self (f*a-c*b)) (sub_nonneg.mpr t)
  unfold h k
  linarith only [l,congrArg (fun z => (a*X+b*Y)*z) e]

theorem order (e : a^2+b^2 = 1) (j : C^2+S^2 = 1) (bp : 0 < b)
    (sp : 0 ≤ S) (t : c*b ≤ f*a) (u : c*S ≤ f*C)
    (g : c*a+f*b < c*C+f*S) : C < a := by
  by_contra! h
  have y := sub_nonneg.mpr h
  have p := mul_lt_mul_of_pos_right g (add_pos_of_pos_of_nonneg bp sp)
  linarith only [p,mul_le_mul_of_nonneg_right (add_le_add t u) y,
    congrArg (fun v => f*v) e,congrArg (fun v => f*v) j]

theorem ratio (n : a^2+b^2 = 1) (j : C^2+S^2 = 1) (u : X^2+Y^2 = 1)
    (cp : 0 ≤ C) (sp : 0 < S) (bp : 0 ≤ b) (lo : C ≤ a) (hi : X ≤ C) :
    (1-X)*(1-(a*C+b*S)) ≤ (1-C)*(1-(a*X+b*Y)) := by
  have g : b ≤ S := by
    apply le_of_sq_le_sq _ sp.le
    linarith only [n,j,pow_le_pow_left₀ cp lo 2]
  have h : 1-a ≤ b*S/(1+C) := by
    rw [le_div_iff₀ (by linarith only [cp])]
    have a1 : a ≤ 1 := by nlinarith only [n,sq_nonneg b]
    linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr a1),
      mul_le_mul_of_nonneg_left g bp,n]
  rw [le_div_iff₀ (by linarith only [cp])] at h
  have y := mul_le_mul_of_nonneg_right (scalar u j) (mul_nonneg bp sp.le)
  apply le_of_mul_le_mul_left _ (show 0 < 1+C by linarith only [cp])
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hi),y,
    congrArg (fun v => b*Y*v) j]

#print axioms fold
#print axioms ratio
end Piercing.Right


import StripReal
open Set
open scoped RealInnerProductSpace
namespace Piercing.Strip

variable {a b L U l u R C S x y z : ℝ}

structure Point (R C S x y : ℝ) : Prop where
  x0 : 0 ≤ x
  y0 : 0 < y
  one : 1 < x^2+y^2
  inside : x^2+y^2 < R^2
  short : x^2+y^2 ≤ (2+x)^2
  angle : x*S ≤ y*C
  right : 1 ≤ x ∨ (R*S ≤ y ∧ 1 ≤ x+R*(1-C)) ∨ x^2+y^2-1 ≤ 2*R*(x*C+y*S-1)
  guard : ∃ V W : ℝ, V^2+W^2 = 1 ∧ y*W-x*V = 1 ∧
    R*((1-V)*C+W*S) ≤ 2

set_option maxHeartbeats 2000000 in
theorem Rect.point (p : Rect a b L U l u x y z)
    (ap : 0 < a) (ar : a ≤ R) (rb : R ≤ b)
    (cl : L ≤ C) (ch : C ≤ U) (hs : 0 ≤ S) (unit : C^2+S^2 = 1) : Point R C S x y := by
  obtain ⟨lp,hu,ll,up,lc,uc,hx,hy,one,inside,short,angle,right,hz,lo,hi,g⟩ := p
  have rp := ap.trans_le ar
  have cp := lp.trans_le cl
  have yp := hy.le
  have sl : l ≤ S := by
    apply le_of_sq_le_sq _ hs
    linarith only [lc,unit,pow_le_pow_left₀ cp.le ch 2]
  have sh : S ≤ u := by
    apply le_of_sq_le_sq _ up
    linarith only [uc,unit,pow_le_pow_left₀ lp.le cl 2]
  refine ⟨hx,hy,one,inside.trans_le (pow_le_pow_left₀ ap.le ar 2),short,
    (mul_le_mul_of_nonneg_left sh hx).trans (angle.trans (mul_le_mul_of_nonneg_left cl yp)),?_,?_⟩
  · rcases right with h|⟨h,k⟩|h
    · exact .inl h
    · exact .inr (.inl ⟨(mul_le_mul rb sh hs (rp.le.trans rb)).trans h,
        k.trans (add_le_add_right (mul_le_mul ar (by linarith) (sub_nonneg.mpr hu) rp.le) _)⟩)
    right;right
    have d : 0 ≤ x*L+y*l-1 := nonneg_of_mul_nonneg_right
      ((sub_nonneg.mpr one.le).trans h) (by positivity)
    exact h.trans (mul_le_mul (show 2*a ≤ 2*R by linarith only [ar]) (by linarith only [mul_le_mul_of_nonneg_left cl hx, mul_le_mul_of_nonneg_left sl yp]) d (by positivity))

  let K := x^2+y^2
  let t := Real.sqrt (K-1)
  have kp : 0 < K := by unfold K;linarith only [one]
  have tp : 0 ≤ t := Real.sqrt_nonneg _
  have eq : t^2 = K-1 := Real.sq_sqrt (sub_nonneg.mpr one.le)
  have le : z ≤ t := le_of_sq_le_sq (lo.trans_eq eq.symm) tp
  have ge : t ≤ z+1/M := le_of_sq_le_sq (eq.trans_le hi) (by have := positive;positivity)
  have bnd : 0 ≤ K-y*t+x := by
    unfold K at *
    linarith only [eq,sq_nonneg (y-t),sq_nonneg x,hx]
  have lt : (K-y*t+x)*C+(x*t+y)*S ≤ U*(K-y*z+x)+u*(x*(z+1/M)+y) := by
    rw [mul_comm _ C,mul_comm _ S]
    apply add_le_add
    · exact mul_le_mul ch (by linarith only [mul_le_mul_of_nonneg_left le yp]) bnd (cp.le.trans ch)
    exact mul_le_mul sh (by linarith only [mul_le_mul_of_nonneg_left ge hx]) (by positivity) up
  have a1 := (mul_le_mul rb lt (add_nonneg (mul_nonneg bnd cp.le)
    (mul_nonneg (by positivity) hs)) (rp.le.trans rb)).trans g
  refine ⟨(y*t-x)/K,(x*t+y)/K,?_,?_,?_⟩
  · field_simp
    unfold K at *
    linear_combination (x^2+y^2)*eq
  · field_simp
    unfold K;ring
  field_simp
  unfold K at *
  linarith only [a1]

#print axioms Rect.point
end Piercing.Strip


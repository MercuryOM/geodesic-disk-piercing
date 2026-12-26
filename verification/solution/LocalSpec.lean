import RightAim
namespace Piercing.Simplified
open Piercing.Right
variable {R C S V D l x y t h d a b : ℝ}

def Normal (R C S V x y : ℝ) :=
  ∃ A B : ℝ, A^2+B^2 = 1 ∧ 1 ≤ A*x+B*y ∧ R*(A*C+B*S+V) ≤ 2

def Aux (R C S V D x y : ℝ) :=
  ∃ A B : ℝ, A^2+B^2 ≤ D^2 ∧ (A-x)^2+(B-y)^2 ≤ D^2 ∧
    ∀ h : ℝ, 0 ≤ h → h ≤ R → D-1+h*V ≤ Real.sqrt ((A-h*C)^2+(B-h*S)^2)

structure Spot (R C S V W H D l x y : ℝ) : Prop where
  xl : 0 ≤ x
  xh : x ≤ 1
  yp : 0 < y
  len : x^2+y^2 = l^2
  low : 1 < l
  high : l ≤ R
  order : x*S < y*C
  rightShort : l ≤ 2+x ∨ l^2 ≤ 4*(2*D-1)
  rightLong : x = 1 ∨ (0 ≤ S ∧ Aim R C S x y)
  leftShort : Aux R C S V D x y ∨
    (W*x+H*y ≤ 0 ∧ l^2 ≤ 4*(2*D-1)) ∨
    (W*x+H*y ≤ 1 ∧ l^2 ≤ 2)
  leftLong : Normal R C S V x y

theorem plane_cs (a b x y : ℝ) : a*x+b*y ≤
    Real.sqrt (a^2+b^2)*Real.sqrt (x^2+y^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (a*y-b*x)]

theorem aux_triangle (a b x y u v : ℝ) : Real.sqrt ((a-u)^2+(b-v)^2) ≤
    Real.sqrt ((a-x)^2+(b-y)^2)+Real.sqrt ((x-u)^2+(y-v)^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [plane_cs (a-x) (b-y) (x-u) (y-v)]

theorem Aux.budget (A : Aux R C S V D x y) (len : x^2+y^2=l^2)
    (dp : 1 ≤ D) (tp : 0 < t) (tu : t ≤ 1) (hp : 0 ≤ h) (hu : h ≤ R)
    (de : d = Real.sqrt ((t*x-h*C)^2+(t*y-h*S)^2)) :
    ∃ M, 0 ≤ M ∧ M ≤ 1+d-h*V ∧ l^2*t*(1-t) ≤ M*(2*D-M) := by
  obtain ⟨a,b,a0,a1,ak⟩ := A
  let u := Real.sqrt ((a-t*x)^2+(b-t*y)^2)
  have un : 0 ≤ u := Real.sqrt_nonneg _
  have ue : u^2 = (a-t*x)^2+(b-t*y)^2 := Real.sq_sqrt (by positivity)
  have g : u^2+l^2*t*(1-t) ≤ D^2 := by
    rw [← len,ue]
    linarith only [mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr tu),
      mul_le_mul_of_nonneg_left a1 tp.le]
  refine ⟨D-u,sub_nonneg.mpr ?_,?_,by linarith only [g]⟩
  · nlinarith only [g,dp,mul_nonneg (mul_nonneg (sq_nonneg l) tp.le) (sub_nonneg.mpr tu)]
  rw [de]
  unfold u
  linarith only [ak h hp hu,aux_triangle a b (t*x) (t*y) (h*C) (h*S)]

theorem Normal.bound (A : Normal R C S V x y)
    (tp : 0 < t) (hp : 0 ≤ h) (hu : h ≤ R)
    (de : d = Real.sqrt ((t*x-h*C)^2+(t*y-h*S)^2)) : t-2 ≤ d-h*V := by
  obtain ⟨a,b,un,c,e⟩ := A
  have pr := plane_cs a b (t*x-h*C) (t*y-h*S)
  rw [un,Real.sqrt_one,one_mul,← de] at pr
  have le : h*(a*C+b*S+V) ≤ 2 := by
    rcases le_total 0 (a*C+b*S+V) with h1|h1
    · exact (mul_le_mul_of_nonneg_right hu h1).trans e
    exact (mul_nonpos_of_nonneg_of_nonpos hp h1).trans (by norm_num)
  linarith only [le,pr,mul_le_mul_of_nonneg_left c tp.le]

#print axioms Normal.bound
#print axioms Aux.budget
end Piercing.Simplified

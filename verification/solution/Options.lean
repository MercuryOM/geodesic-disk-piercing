import Scene
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

theorem ordinary (dl : R-R*C ≤ 2) (xp : 0 ≤ x) (xh : x ≤ 1)
    (cond : ((R*C-x)^2+(R*S-y)^2 ≤ (R-1)^2) ∨
      (R*S ≤ y ∧ R*C-x ≤ R-1)) : Aim R C S x y := by
  refine ⟨R,g.rp.le,le_rfl,by linarith,?_,?_⟩
  · intro a b unit bp ap
    rcases cond with h|⟨yb,xa⟩
    · have eq : x^2+y^2-1 ≤ 2*R*(x*C+y*S-1) := by
        linarith only [h,congrArg (fun z => R^2*z) g.unit]
      linarith only [circle unit g.unit g.lo.le eq]
    have ah : a ≤ 1 := by nlinarith only [unit,sq_nonneg b]
    linarith only [mul_le_mul_of_nonneg_right yb bp,mul_le_mul_of_nonneg_right xa ap,
      mul_le_mul_of_nonneg_left ah (sub_nonneg.mpr g.lo.le)]
  intro a b unit bp _
  rcases cond with h|⟨yb,_⟩
  · have eq : x^2+y^2-1 ≤ 2*R*(x*C+y*S-1) := by
      linarith only [h,congrArg (fun z => R^2*z) g.unit]
    linarith only [circle unit g.unit g.lo.le eq,dl]
  have ah : a ≤ 1 := by nlinarith only [unit,sq_nonneg b]
  have al : -1 ≤ a := by nlinarith only [unit,sq_nonneg b]
  linarith only [mul_le_mul_of_nonneg_right yb bp,mul_le_mul_of_nonneg_right ah (mul_pos g.rp g.cp).le,
    mul_le_mul_of_nonneg_left al xp,xh]

theorem above (sp : 0 ≤ S) (xp : 0 ≤ x) (xh : x ≤ 1) (yb : R*S ≤ y)
    (xa : R*C-x ≤ R-1) (dl : R-R*C ≤ 2) : x=1 ∨ 0 ≤ S ∧ Aim R C S x y :=
  Or.inr ⟨sp,g.ordinary dl xp xh (Or.inr ⟨yb,xa⟩)⟩

theorem order (xp : 0 ≤ x) (yp : 0 < y) (xa : x < R*C) (yb : R*S ≤ y) : x*S < y*C := by
  apply lt_of_mul_lt_mul_left _ g.rp.le
  linarith only [mul_lt_mul_of_pos_left xa yp,mul_le_mul_of_nonneg_left yb xp]

theorem normal (sp : 0 ≤ S) (tp : 0 < t)
    (cost : 0 ≤ t^2-(R*S)*t+1-R*C)
    (height : (1+x)*t^2+(1-x) ≤ 2*t*y) : Normal R C S V x y := by
  have den : 0 < 1+t^2 := by positivity
  refine ⟨(1-t^2)/(1+t^2),2*t/(1+t^2),?_,?_,?_⟩
  · field_simp;ring
  · field_simp;linarith only [height]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (g.vc sp) _) g.rp.le)
  field_simp
  linarith only [cost]

theorem aux_proj (sp : 0 ≤ S) {X Y : ℝ}
    (a0 : X^2+Y^2 ≤ t^2) (a1 : (X-x)^2+(Y-y)^2 ≤ t^2)
    (unit : a^2+b^2=1) (line : a*X+b*Y ≤ 1-t)
    (wx : W ≤ a) (wy : H ≤ b) : Aux R C S V t x y := by
  refine ⟨X,Y,a0,a1,?_⟩
  intro h hp _
  have h0 : V ≤ a*C+b*S := by
    rw [g.dot]
    exact add_le_add (mul_le_mul_of_nonneg_right wx g.cp.le) (mul_le_mul_of_nonneg_right wy sp)
  have pr := plane_cs (-a) (-b) (X-h*C) (Y-h*S)
  rw [neg_sq,neg_sq,unit,Real.sqrt_one,one_mul] at pr
  linarith only [pr,line,mul_le_mul_of_nonneg_left h0 hp]

theorem flat (sp : 0 ≤ S) (eq : a^2 = 2*t-1)
    (inD : (y-a)^2 ≤ (1-x)*(2*t-1+x)) : Aux R C S V t x y := by
  apply g.aux_proj (X:=1-t) (Y:=a) (a:=1) (b:=0) sp _ _ (by norm_num)
    (by linarith) g.wh g.down <;> linarith only [eq,inD]
end Scene
#print axioms Scene.normal
#print axioms Scene.ordinary
end Piercing.Simplified

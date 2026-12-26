import Options
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}

def Window (R x y : ℝ) :=
  (1/2 ≤ x ∧ x ≤ 1 ∧ y ≤ Real.sqrt (R-1)+Real.sqrt R*(0.235+0.345*(1-x))) ∨
  (1/4 ≤ x ∧ x ≤ 1/2 ∧ y^2 ≤ 1.5*R)

theorem inside_affine {X Y A B : ℝ} (yp : 1 ≤ y) (by' : 2*Y ≤ 1+A)
    (bp : 0 ≤ B) (xh : X ≤ 1/4)
    (edge : (X-1)^2+(Y-A)^2 ≤ D^2)
    (mid : (X-1/2)^2+(Y-(A+B/2))^2 ≤ D^2)
    (range : (1/2 ≤ x ∧ x ≤ 1 ∧ y ≤ A+B*(1-x)) ∨
      (1/4 ≤ x ∧ x ≤ 1/2 ∧ y ≤ A+B/2)) :
    (X-x)^2+(Y-y)^2 ≤ D^2 := by
  rcases range with ⟨l,u,h⟩|⟨l,u,h⟩
  · have a : (Y-y)^2 ≤ (Y-(A+B*(1-x)))^2 := by
      have e : 2*Y ≤ y+(A+B*(1-x)) := by linarith only [yp,by',mul_nonneg bp (sub_nonneg.mpr u)]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e)]
    have t : 0 ≤ (1+B^2)*(x-1/2)*(1-x) := by
      exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr l)) (sub_nonneg.mpr u)
    linarith only [a,t,mul_le_mul_of_nonneg_left edge (sub_nonneg.mpr l),
      mul_le_mul_of_nonneg_left mid (sub_nonneg.mpr u)]
  have a : (Y-y)^2 ≤ (Y-(A+B/2))^2 := by nlinarith
  nlinarith only [a,mid,xh,l,u]

namespace Scene
variable (g : Scene R C S W H V D)
include g
theorem middle_aux (sp : 0 ≤ S) (big : 2 < R) (yp : 1 ≤ y)
    (window : Window R x y) (ds : (D = 100/87 ∧ R ≤ 3.2) ∨ (D = 4/3 ∧ 3.2 ≤ R))
    (wx : W ≤ 9831/10169) (wy : H ≤ -2600/10169) : Aux R C S V D x y := by
  have r := Real.sq_sqrt (show 0 ≤ R by linarith)
  have a := Real.sq_sqrt (show 0 ≤ R-1 by linarith)
  have hi := g.hi
  rcases ds with ⟨ds,h⟩|⟨ds,h⟩
  · apply g.aux_proj (X:=0.1468) (Y:=1.1399) sp (by rw [ds];norm_num) _ (by norm_num)
      (by rw [ds];norm_num) wx wy
    apply inside_affine (A:=1.905) (B:=0.62) yp (by norm_num) (by norm_num) (by norm_num)
      (by rw [ds];norm_num) (by rw [ds];norm_num)
    rcases window with ⟨l,u,q⟩|⟨l,u,q⟩
    · have h1 : Real.sqrt (R-1) ≤ 1.484 := by nlinarith
      have h2 : Real.sqrt R ≤ 1.789 := by nlinarith
      exact Or.inl ⟨l,u,by linarith only [q,h1,u,mul_le_mul_of_nonneg_right h2 (show 0 ≤ 0.235+0.345*(1-x) by linarith)]⟩
    exact Or.inr ⟨l,u,by nlinarith⟩
  apply g.aux_proj (X:=0.0077) (Y:=1.3332) sp (by rw [ds];norm_num) _ (by norm_num)
    (by rw [ds];norm_num) wx wy
  apply inside_affine (A:=2.205) (B:=0.69) yp (by norm_num) (by norm_num) (by norm_num)
    (by rw [ds];norm_num) (by rw [ds];norm_num)
  rcases window with ⟨l,u,q⟩|⟨l,u,q⟩
  · have h1 : Real.sqrt (R-1) ≤ 1.733 := by nlinarith
    have h2 : Real.sqrt R ≤ 2 := by nlinarith
    exact Or.inl ⟨l,u,by linarith only [q,h1,u,mul_le_mul_of_nonneg_right h2 (show 0 ≤ 0.235+0.345*(1-x) by linarith)]⟩
  exact Or.inr ⟨l,u,by nlinarith⟩

#print axioms middle_aux
end Scene
end Piercing.Simplified

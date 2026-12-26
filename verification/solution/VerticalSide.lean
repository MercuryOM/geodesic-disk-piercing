import Options
import LocalScalar
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

theorem vert_normal (sp : 0 ≤ S) (cases : (l=2 ∧ R ≤ 3.8) ∨ l=2.1) :
    Normal R C S V 0 l := by
  have rp := g.rp
  have lp : 2 ≤ l := by rcases cases with h|h <;> linarith
  let b := 1/l
  let a := Real.sqrt (1-b^2)
  have bp : 0 < b := by unfold b;exact one_div_pos.mpr (by linarith)
  have bl : b*l=1 := div_mul_cancel₀ _ (by linarith)
  have bh : b ≤ 1/2 := by nlinarith
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have ae : a^2 = 1-b^2 := Real.sq_sqrt (by nlinarith)
  refine ⟨-a,b,by linarith,by linarith,?_⟩
  have h0 : R^2*((1-a)^2+b^2) ≤ 4 := by
    rcases cases with ⟨_,ru⟩|h
    · have h1 : 0.865 ≤ a := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left (show (1-a)^2+b^2 ≤ 0.27 by linarith) (sq_nonneg R),
        show R^2 ≤ 3.8^2 by nlinarith]
    have h1 : 0.875 ≤ a := by rw [h] at bl;nlinarith
    linarith only [mul_le_mul_of_nonneg_left (show (1-a)^2+b^2 ≤ 0.25 by linarith) (sq_nonneg R),
      show R^2 ≤ 4^2 by nlinarith [g.hi]]
  have pr := plane_cs (1-a) b C S
  rw [g.unit,Real.sqrt_one,mul_one] at pr
  have le : R*Real.sqrt ((1-a)^2+b^2) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [h0]
  linarith only [le,mul_le_mul_of_nonneg_left pr rp.le,mul_le_mul_of_nonneg_left (g.vc sp) rp.le]

theorem vert_aim (sp : 0 ≤ S) (big : 2 < R) (low : 1.15 ≤ R-R*C)
    (cases : (l=2 ∧ R ≤ 3.8) ∨ (l=2.1 ∧ 3.8 < R)) : Aim R C S 0 l := by
  have rp := g.rp
  have cp := g.cp
  have hi := g.hi
  have sizes : 2 ≤ l ∧ l ≤ 2.1 := by rcases cases with h|h <;> constructor <;> linarith
  rcases le_or_gt (R-R*C) 2 with dl|dl
  · obtain ⟨h1,h2⟩ := vertA _ _ _ big hi low g.du.le (mul_nonneg rp.le sp) g.be
    apply g.ordinary dl le_rfl zero_le_one
    left
    have r : 2*R+l^2-1 ≤ 2*l*(R*S) := by
      rcases cases with ⟨h,_⟩|⟨h,u⟩
      · rw [h];linarith
      rw [h];exact h2 u
    linarith only [r,congrArg (fun z => R^2*z) g.unit]
  have ch : C ≤ 1/2 := by nlinarith
  have p1 : 0 < 1-C := by linarith
  let L := 2/(1-C)
  have hl : 1 ≤ L := (le_div_iff₀ p1).mpr (by linarith)
  have el : L*(1-C) = 2 := div_mul_cancel₀ _ p1.ne'
  refine ⟨L,by linarith,(div_le_iff₀ p1).mpr (by linarith),el.le,?_,?_⟩
  · intro a b unit _ _
    have cost : (0:ℝ)^2+l^2-1 ≤ 2*L*(0*C+l*S-1) := by
      apply le_of_mul_le_mul_right _ p1
      rw [mul_right_comm (2*L),mul_assoc 2 L,el]
      linarith only [vertB _ _ _ cp.le ch sp g.unit sizes.1 sizes.2]
    linarith only [circle unit g.unit hl cost]
  intro a b unit bp ab
  have ah : a ≤ 1 := by nlinarith only [unit,sq_nonneg b]
  have r : R*S ≤ 2*l := by linarith [mul_le_of_le_one_right rp.le g.sh]
  linarith only [mul_le_mul_of_nonneg_left ah (mul_pos rp cp).le,mul_le_mul_of_nonneg_right r bp,ab]

theorem vertical (sp : 0 ≤ S) (big : 2 < R) (low : 1.15 ≤ R-R*C) :
    Found R C S W H V D := by
  let l := if R ≤ 3.8 then (2:ℝ) else 2.1
  have cases : (l=2 ∧ R ≤ 3.8) ∨ (l=2.1 ∧ 3.8 < R) := by
    unfold l;split
    · exact Or.inl ⟨rfl,by assumption⟩
    exact Or.inr ⟨rfl,by linarith⟩
  have dp := g.dp
  have bounds : 2 ≤ l ∧ l ≤ R ∧ l^2 ≤ 4*(2*D-1) := by
    rcases cases with ⟨e,_⟩|⟨e,q⟩
    · rw [e];exact ⟨le_rfl,big.le,by linarith⟩
    rw [e];have := g.bounds.2.2 q;exact ⟨by norm_num,by linarith,by linarith⟩
  have lp : 0 < l := by linarith
  exact g.pick dp le_rfl (g.dr (by nlinarith)) le_rfl zero_le_one lp (by nlinarith)
    (by nlinarith [bounds.2.1]) (by rw [zero_mul];exact mul_pos lp g.cp)
    (Or.inr (by linarith)) (Or.inr ⟨sp,g.vert_aim sp big low cases⟩)
    (Or.inr (Or.inl ⟨by linarith [mul_nonpos_of_nonpos_of_nonneg g.down lp.le],by linarith⟩))
    (g.vert_normal sp (cases.imp_right And.left))

#print axioms vertical
end Scene
end Piercing.Simplified

import MiddleAux
import HeightScalar
import LocalScalar
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

theorem diag_normal (sp : 0 ≤ S) (big : 2 < R) (row :
    (0.5 ≤ R-R*C ∧ R-R*C ≤ 0.8 ∧ x = 1/2 ∧ 1.5*R ≤ y^2) ∨
    (0.8 ≤ R-R*C ∧ R-R*C ≤ 1.15 ∧ x = 1/4 ∧ 1.25*R ≤ y^2)) (yp : 0 ≤ y) :
    Normal R C S V x y := by
  let s := Real.sqrt R
  let r := 1/R
  let d := R-R*C
  let b := R*S/s
  have rp := g.rp
  have rl : 1/4 ≤ r := (le_div_iff₀ rp).mpr (by linarith [g.hi])
  have rh : r ≤ 1/2 := (div_le_iff₀ rp).mpr (by linarith)
  have re : r*R=1 := div_mul_cancel₀ _ rp.ne'
  have se : s^2 = R := Real.sq_sqrt rp.le
  have ps : 0 < s := Real.sqrt_pos.mpr rp
  have be : b*s=R*S := div_mul_cancel₀ _ ps.ne'
  have bs : b^2=d*(2-d*r) := by
    apply mul_right_cancel₀ rp.ne'
    have h : b^2*R = (R*S)^2 := by rw [← be,mul_pow,se]
    rw [h,g.be]
    change d*(2*R-d) = _
    linear_combination d^2*re
  have gen (t a : ℝ) (tp : 0 < t) (ay : a*s ≤ y)
      (cost : b*t ≤ t^2+(1+d)*r-1)
      (height : (1+x)*t^2+(1-x)*r ≤ 2*a*t) : Normal R C S V x y := by
    apply g.normal sp (mul_pos tp ps)
    · rw [mul_pow,se,← be]
      have c := mul_le_mul_of_nonneg_right cost rp.le
      have e : d+R*C=R := by unfold d;ring
      linarith only [c,e,congrArg (fun z => (1+d)*z) re,congrArg (fun z => b*t*z) se]
    rw [mul_pow,se]
    linarith only [mul_le_mul_of_nonneg_right height rp.le,congrArg (fun z => (1-x)*z) re,
      mul_le_mul_of_nonneg_left ay (mul_pos tp ps).le,congrArg (fun z => a*t*z) se]
  rcases row with ⟨l,h,rfl,y2⟩|⟨l,h,rfl,y2⟩
  · obtain ⟨c,e⟩ := diagonalOne r d b _ rl rh l h bs rfl
    exact gen (1.555-(r-1/4)/2) 1.21 (by linarith) (by nlinarith only [y2,se,yp,rp]) c (by linarith only [e])
  obtain ⟨c,e⟩ := diagonalTwo r d b _ rl rh l h bs rfl
  exact gen (1.68-(r-1/4)/2) 1.11 (by linarith) (by nlinarith only [y2,se,yp,rp]) c (by linarith only [e])

theorem diag_aux (sp : 0 ≤ S) (big : 2 < R) (yp : 1 ≤ y) (ye : y^2 ≤ 1.5*R)
    (xp : 1/4 ≤ x) (xh : x ≤ 1/2) : Aux R C S V D x y := by
  rcases g.sizes with e|⟨ds,wx,wy⟩
  · have tp : 0 ≤ 2*D-1 := by linarith [g.dp]
    exact g.flat sp (Real.sq_sqrt tp) (groundDiag _ _ _ _ _ big.le g.hi.le
      (by rw [e]) (Real.sqrt_nonneg _) (Real.sq_sqrt tp) yp ye xp xh)
  exact g.middle_aux sp big yp (Or.inr ⟨xp,xh,ye⟩) ds wx wy

theorem diagonal (sp : 0 ≤ S) (big : 2 < R) (lo : 0.5 ≤ R-R*C) (hi : R-R*C ≤ 1.15) :
    Found R C S W H V D := by
  have rh := g.hi.le
  have rp := g.rp
  have cp : 0.425 ≤ C := by nlinarith
  have bp := mul_nonneg rp.le sp
  have dr := g.dr (by nlinarith)
  rcases le_or_gt (R-R*C) 0.8 with q|q
  · let y := Real.sqrt (1.5*R)
    have yp : 0 ≤ y := Real.sqrt_nonneg _
    have ye : y^2=1.5*R := Real.sq_sqrt (by positivity)
    have yl : 1.5 ≤ y := by nlinarith
    have yb : R*S ≤ y := by
      have e : (R*S)^2 ≤ 0.8*(2*R-0.8) := by linarith only [g.be,mul_nonneg (sub_nonneg.mpr q) (show 0 ≤ 2*R-0.8-(R-R*C) by linarith)]
      nlinarith
    exact g.pick g.dp le_rfl dr (x:=1/2) (by norm_num) (by norm_num) (show 0 < y by linarith)
      (by linarith) (by nlinarith) (by nlinarith [g.sh]) (Or.inl (by linarith))
      (g.above sp (by norm_num) (by norm_num) yb (by linarith) (by linarith))
      (Or.inl (g.diag_aux sp big (by linarith) ye.le (by norm_num) le_rfl))
      (g.diag_normal sp big (Or.inl ⟨lo,q,rfl,ye.ge⟩) yp)
  let y := Real.sqrt (min (1.5*R) 5)
  have yp : 0 ≤ y := Real.sqrt_nonneg _
  have ye : y^2 = min (1.5*R) 5 := Real.sq_sqrt (by positivity)
  have yl : 1.25*R ≤ y^2 := by rw [ye];exact le_min (by linarith) (by linarith)
  have yh := ye.trans_le (min_le_left _ _)
  have y1 : 1 ≤ y := by nlinarith
  have cond := diagB _ _ _ _ big.le rh q.le hi g.be bp yl yp
  apply g.pick g.dp le_rfl dr (x:=1/4) (by norm_num) (by norm_num) (show 0 < y by linarith)
    (by linarith) (by nlinarith) (by nlinarith [g.sh]) (Or.inl (by linarith [ye.trans_le (min_le_right _ _)]))
    (Or.inr ⟨sp,g.ordinary (by linarith) (by norm_num) (by norm_num) ?_⟩)
    (Or.inl (g.diag_aux sp big y1 yh le_rfl (by norm_num)))
    (g.diag_normal sp big (Or.inr ⟨q.le,hi,rfl,yl⟩) yp)
  rcases le_total (R*S) y with h|h
  · exact Or.inr ⟨h,by linarith⟩
  rw [max_eq_right (sub_nonneg.mpr h)] at cond
  left;linarith only [cond]

#print axioms diagonal
end Scene
end Piercing.Simplified

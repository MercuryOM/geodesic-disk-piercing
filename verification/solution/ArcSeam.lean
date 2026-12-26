import ArcCert
import TableSpec
open Set
noncomputable section
namespace Piercing.Simplified.Arc
variable {a b t x y A B u v r w d : ℝ}

theorem switch (p : Patch) (ab : a ≤ b) (left : p.loss a ≤ 1) (right : 1 ≤ p.loss b) :
    ∃ t ∈ Icc a b, p.loss t = 1 := by
  have h : Continuous p.loss := continuous_iff_continuousAt.mpr fun t =>
    ((dl p.s0 p.sx p.sy t).continuousAt : ContinuousAt p.loss t)
  exact intermediate_value_Icc ab h.continuousOn ⟨left,right⟩

def CutOK (p : Patch) (x y a b r : ℝ) :=
  0 < x ∧ 0 < y ∧ 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
  Y a*x ≤ X a*y ∧ X b*y ≤ Y b*x ∧ 0 ≤ r ∧ r^2 ≤ x^2+y^2 ∧
  p.sx ≤ 0 ∧ 0 ≤ p.sy ∧ p.loss b ≤ r ∧
  (x-p.px)^2+(y-p.py)^2 ≤ (r-p.loss b)^2 ∧
  0 ≤ p.base ∧ p.base^2*(x^2+y^2) ≤ 1 ∧ p.ax*x+p.ay*y ≤ 1 ∧ p.bx*x+p.by'*y ≤ 1

def Seam (p : Patch) (x y a b t : ℝ) :=
  t ∈ Icc a b ∧
  ∃ R : ℝ, 0 < R ∧ R*X t=x ∧ R*Y t=y ∧ R*p.lam t ≤ 1 ∧
    Real.sqrt ((x-p.px)^2+(y-p.py)^2) ≤ R-p.loss t

theorem seam (p : Patch) (h : CutOK p x y a b r) : ∃ t, Seam p x y a b t := by
  obtain ⟨xp,yp,ap,ab,b1,la,lb,rp,re,xn,sy,sl,eq,bp,bd,f,g⟩ := h
  have c : Continuous (fun t => Y t*x-X t*y) := by
    exact continuous_iff_continuousAt.mpr fun t => (((dy t).continuousAt.mul continuousAt_const).sub
      ((dx t).continuousAt.mul continuousAt_const))
  obtain ⟨t,mem,e⟩ := intermediate_value_Icc ab c.continuousOn
    (show (0:ℝ) ∈ Icc (Y a*x-X a*y) (Y b*x-X b*y) from ⟨sub_nonpos.mpr la,sub_nonneg.mpr lb⟩)
  change Y t*x-X t*y = 0 at e
  have tp := ap.trans mem.1
  have th := mem.2.trans b1
  have xt : 0 ≤ X t := div_nonneg (by nlinarith) (by positivity)
  have yt : 0 ≤ Y t := by unfold Y;positivity
  let R := X t*x + Y t*y
  have un := quarter_unit t
  have ex : R*X t=x := by unfold R;linear_combination x*un - Y t*e
  have ey : R*Y t=y := by unfold R;linear_combination y*un + X t*e
  have pos : 0 < R := pos_of_mul_pos_left (ex.trans_gt xp) xt
  have rs : R^2=x^2+y^2 := by
    rw [← ex,← ey,mul_pow,mul_pow,← mul_add,un,mul_one]
  refine ⟨t,mem,R,pos,ex,ey,?_,?_⟩
  · rw [Patch.lam,mul_max_of_nonneg _ _ pos.le,mul_max_of_nonneg _ _ pos.le]
    refine max_le ?_ (max_le ?_ ?_)
    · apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow,rs];linarith only [bd]
    · unfold Patch.first
      linarith only [f,congrArg (fun z => p.ax*z) ex,congrArg (fun z => p.ay*z) ey]
    unfold Patch.second
    linarith only [g,congrArg (fun z => p.bx*z) ex,congrArg (fun z => p.by'*z) ey]
  have le : p.loss t ≤ p.loss b := by
    unfold Patch.loss
    linarith only [mul_le_mul_of_nonpos_left (x_dec tp mem.2) xn,
      mul_le_mul_of_nonneg_left (y_inc tp mem.2 b1) sy]
  have rr : r ≤ R := by nlinarith only [pos,rs,re,rp]
  exact (Real.sqrt_le_iff.mpr ⟨sub_nonneg.mpr sl,eq⟩).trans (sub_le_sub rr le)

theorem single_root {n m : ℝ} (_hn : 0 ≤ n) (hm : n ≤ m^2) (mp : 0 ≤ m) :
    Real.sqrt n ≤ m := Real.sqrt_le_iff.mpr ⟨mp,hm⟩

#print axioms seam
#print axioms switch
end Piercing.Simplified.Arc

import LocalSpec
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}

structure Scene (R C S W H V D : ℝ) : Prop where
  lo : 1 < R
  hi : R < 4
  cp : 0 < C
  unit : C^2+S^2 = 1
  east : 7/9 ≤ W
  south : -2/3 ≤ H
  down : H ≤ 0
  axis : W^2+H^2 = 1
  dot : V = W*C+H*S
  side : 0 ≤ W*S-H*C
  dp : 1 ≤ D
  sizes : D = max 1 (0.44*R) ∨
    ((D = 100/87 ∧ R ≤ 3.2) ∨ (D = 4/3 ∧ 3.2 ≤ R)) ∧
    W ≤ 9831/10169 ∧ H ≤ -2600/10169

def Found (R C S W H V D : ℝ) :=
  ∃ d l x y, 1 ≤ d ∧ d ≤ D ∧ d ≤ R ∧ Spot R C S V W H d l x y

namespace Scene
variable (g : Scene R C S W H V D)
include g
theorem rp : 0 < R := by linarith [g.lo]
theorem ch : C ≤ 1 := by nlinarith only [g.unit,sq_nonneg S]
theorem sh : S ≤ 1 := by nlinarith only [g.unit,sq_nonneg C]
theorem wh : W ≤ 1 := by nlinarith only [g.axis,sq_nonneg H]
theorem vh : V ≤ 1 := g.dot.trans_le (scalar g.axis g.unit)
theorem vc (sp : 0 ≤ S) : V ≤ C := by
  rw [g.dot]
  linarith only [mul_nonpos_of_nonpos_of_nonneg g.down sp,mul_le_mul_of_nonneg_right g.wh g.cp.le]
theorem delta : 0 ≤ R-R*C := sub_nonneg.mpr (mul_le_of_le_one_right g.rp.le g.ch)
theorem du : R-R*C < R := sub_lt_self _ (mul_pos g.rp g.cp)
theorem be : (R*S)^2 = (R-R*C)*(2*R-(R-R*C)) := by
  linarith only [congrArg (fun z => R^2*z) g.unit]
theorem bounds : D ≤ 1.76 ∧ R/5 ≤ D-1/2 ∧ (3.8 < R → 4/3 ≤ D) := by
  have := g.hi
  rcases g.sizes with h|⟨⟨h,h'⟩|⟨h,h'⟩,_⟩
  · rw [h]
    rcases le_total 1 (0.44*R) with q|q
    · rw [max_eq_right q];refine ⟨by linarith,by linarith,fun _ => by linarith⟩
    rw [max_eq_left q];refine ⟨by linarith,by linarith,fun _ => by linarith⟩
  · refine ⟨by linarith,by linarith,fun _ => by linarith⟩
  refine ⟨by linarith,by linarith,fun _ => by linarith⟩
theorem dr (l : 2 ≤ R^2) : D ≤ R := by
  have := g.lo
  rcases g.sizes with h|⟨⟨h,h'⟩|⟨h,h'⟩,_⟩
  · rw [h];exact max_le (by linarith) (by linarith)
  · nlinarith
  linarith

theorem pick {d : ℝ} (dl : 1 ≤ d) (dh : d ≤ D) (dr : d ≤ R)
    (xp : 0 ≤ x) (xh : x ≤ 1) (yp : 0 < y) (lp : 1 < x^2+y^2) (lh : x^2+y^2 ≤ R^2)
    (order : x*S < y*C) (rs : y^2 ≤ 4*(1+x) ∨ x^2+y^2 ≤ 4*(2*d-1))
    (rl : x=1 ∨ (0 ≤ S ∧ Aim R C S x y))
    (ls : Aux R C S V d x y ∨ (W*x+H*y ≤ 0 ∧ x^2+y^2 ≤ 4*(2*d-1)) ∨
      (W*x+H*y ≤ 1 ∧ x^2+y^2 ≤ 2))
    (ll : Normal R C S V x y) : Found R C S W H V D := by
  let l := Real.sqrt (x^2+y^2)
  have len : l^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have nn : 0 ≤ l := Real.sqrt_nonneg _
  refine ⟨d,l,x,y,dl,dh,dr,xp,xh,yp,len.symm,by nlinarith only [len,lp,nn],
    by nlinarith only [len,lh,g.rp],order,?_,rl,?_,ll⟩
  · rcases rs with h|h
    · left;nlinarith only [xp,h,len]
    right;rwa [len]
  rwa [len]
end Scene
#print axioms Scene.pick
end Piercing.Simplified

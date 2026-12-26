import Quarter
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Set
noncomputable section
namespace Piercing.Simplified.Arc
variable {a b t x y A B u v r w d : ℝ}

def speed (t : ℝ) := 2/(1+t^2)
def line (a x y t : ℝ) := a+x*X t+y*Y t
def slope (x y t : ℝ) := -x*Y t+y*X t

theorem dx (t : ℝ) : HasDerivAt X (-speed t*Y t) t := by
  have p := (hasDerivAt_id' t).pow 2
  have f := (p.const_sub 1).div (p.const_add 1) (by change (1:ℝ)+t^2 ≠ 0;positivity)
  unfold X
  convert f using 1
  simp only [Pi.pow_apply];unfold speed Y;field_simp;ring

theorem dy (t : ℝ) : HasDerivAt Y (speed t*X t) t := by
  have p := (hasDerivAt_id' t).pow 2
  have f := ((hasDerivAt_id' t).const_mul 2).div (p.const_add 1) (by change (1:ℝ)+t^2 ≠ 0;positivity)
  unfold Y
  convert f using 1
  simp only [Pi.pow_apply];unfold speed X;field_simp;ring

theorem dl (a x y t : ℝ) : HasDerivAt (line a x y) (speed t*slope x y t) t := by
  unfold line
  convert (((dx t).const_mul x).const_add a).add ((dy t).const_mul y) using 1
  unfold slope;ring

theorem ds (a x y t : ℝ) : HasDerivAt (slope x y) (speed t*(a-line a x y t)) t := by
  unfold slope
  convert ((dy t).const_mul (-x)).add ((dx t).const_mul y) using 1
  unfold line;ring

def Bend (H J K : ℝ → ℝ) := ∀ t, HasDerivAt H (speed t*J t) t ∧
  HasDerivAt J (speed t*(K t-H t)) t

def price (d : ℝ) (S L : ℝ → ℝ) (t : ℝ) := 2*S t+L t*(d-S t^2)
def tangent (d : ℝ) (S T L M : ℝ → ℝ) (t : ℝ) :=
  2*T t+M t*(d-S t^2)-2*L t*S t*T t
def curvature (A B d : ℝ) (S T L M : ℝ → ℝ) (t : ℝ) :=
  2*A+B*(d-S t^2)-2*L t*(T t^2+S t*(A-S t))-4*M t*S t*T t

theorem formula (d A x y B u v : ℝ) :
    let S := line A x y
    let T := slope x y
    let L := line B u v
    let M := slope u v
    Bend (price d S L) (tangent d S T L M) (curvature A B d S T L M) := by
  intro S T L M t
  have p : HasDerivAt S (speed t*T t) t := dl A x y t
  have q : HasDerivAt T (speed t*(A-S t)) t := ds A x y t
  have r : HasDerivAt L (speed t*M t) t := dl B u v t
  have h : HasDerivAt M (speed t*(B-L t)) t := ds B u v t
  have k := (p.pow 2).const_sub d
  constructor
  · unfold price
    convert (p.const_mul 2).add (r.mul k) using 1
    simp only [Pi.pow_apply];unfold tangent;ring
  unfold tangent
  convert ((q.const_mul 2).add (h.mul k)).sub (((r.const_mul 2).mul p).mul q) using 1
  simp only [Pi.pow_apply,Pi.mul_apply];unfold price curvature;ring

def support (H J : ℝ → ℝ) (x y t : ℝ) :=
  H t*(X t*x+Y t*y)+J t*(X t*y-Y t*x)
variable {H J K : ℝ → ℝ}
theorem support_deriv (h : Bend H J K) (x y t : ℝ) :
    HasDerivAt (support H J x y) (speed t*K t*(X t*y-Y t*x)) t := by
  unfold support
  convert ((h t).1.mul (((dx t).mul_const x).add ((dy t).mul_const y))).add
    ((h t).2.mul (((dx t).mul_const y).sub ((dy t).mul_const x))) using 1
  simp only [Pi.add_apply,Pi.sub_apply];ring

theorem positive_det (ha : 0 ≤ a) (ab : a ≤ b) : 0 ≤ X a*Y b-Y a*X b := by
  unfold X Y
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ab) (show 0 ≤ 1+a*b from
    add_nonneg zero_le_one (mul_nonneg ha (ha.trans ab)))]

#print axioms formula
end Piercing.Simplified.Arc

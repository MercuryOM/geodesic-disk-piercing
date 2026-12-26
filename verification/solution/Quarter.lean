import FarArc
namespace Piercing.Simplified
noncomputable section
def X (t : ℝ) := (1-t^2)/(1+t^2)
def Y (t : ℝ) := 2*t/(1+t^2)
variable {a b t : ℝ}
theorem quarter_unit (t : ℝ) : X t ^2 + Y t ^2 = 1 := by
  unfold X Y
  field_simp
  ring

theorem x_dec (ha : 0 ≤ a) (hab : a ≤ b) : X b ≤ X a := by
  unfold X
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [pow_le_pow_left₀ ha hab 2]

theorem y_inc (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Y a ≤ Y b := by
  unfold Y
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_of_le_one_right ha hb
  linarith only [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1-a*b by linarith)]

set_option maxHeartbeats 800000 in
theorem quarter_cone (ha : 0 ≤ a) (at' : a ≤ t) (tb : t ≤ b) (ab : a < b) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 1 ≤ u+v ∧
    X t = u*X a+v*X b ∧ Y t = u*Y a+v*Y b := by
  have ht := ha.trans at'
  have hb := ha.trans ab.le
  have pos := sub_pos.mpr ab
  have non := sub_nonneg.mpr at'
  have non' := sub_nonneg.mpr tb
  let d := (b-a)*(1+a*b)*(1+t^2)
  let u := (b-t)*(1+t*b)*(1+a^2)/d
  let v := (t-a)*(1+a*t)*(1+b^2)/d
  have hd : 0 < d := by unfold d;positivity
  refine ⟨u,v,by unfold u;positivity,by unfold v;positivity,?_,?_,?_⟩
  · unfold u v
    rw [← add_div,le_div_iff₀ hd]
    unfold d
    linarith only [mul_nonneg (mul_nonneg non non') pos.le]
  · unfold X u v d
    field_simp
    ring
  unfold Y u v d
  field_simp
  ring

/-- All coordinates have been reflected to the positive quadrant, including
    the coefficients of linear forms. -/
structure Patch where
  px : ℝ
  py : ℝ
  s0 : ℝ
  sx : ℝ
  sy : ℝ
  base : ℝ
  ax : ℝ
  ay : ℝ
  bx : ℝ
  by' : ℝ

namespace Patch
variable (p : Patch)
def loss (t : ℝ) := p.s0+p.sx*X t+p.sy*Y t
def dot (t : ℝ) := p.px*X t+p.py*Y t
def sq := p.px^2+p.py^2
def first (t : ℝ) := p.ax*X t+p.ay*Y t
def second (t : ℝ) := p.bx*X t+p.by'*Y t
def lam (t : ℝ) := max p.base (max (p.first t) (p.second t))
def OK (t : ℝ) := Test (p.dot t) (p.loss t) (p.lam t) p.sq

end Patch
end
end Piercing.Simplified

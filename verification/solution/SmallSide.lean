import Options
import LocalScalar
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

set_option maxHeartbeats 650000 in
theorem small_side (sp : 0 ≤ S) (rr : 2 ≤ R^2) (rh : R ≤ 2) :
    Found R C S W H V D := by
  let d := R-R*C
  let x := max 0 (1-d)
  let b := R*S
  let u := Real.sqrt (1-x^2)
  let v := Real.sqrt (R^2-x^2)
  let y := min v (1+u)
  have rp := g.rp
  have rl := g.lo
  have cp := g.cp
  have dp : 0 ≤ d := g.delta
  have xp : 0 ≤ x := le_max_left _ _
  have xl : 1-d ≤ x := le_max_right _ _
  have xh : x ≤ 1 := max_le zero_le_one (by linarith)
  have xa : x < R*C := max_lt (mul_pos rp cp) (by unfold d;linarith)
  have up : 0 ≤ u := Real.sqrt_nonneg _
  have ue : u^2 = 1-x^2 := Real.sq_sqrt (by nlinarith)
  have vp : 0 ≤ v := Real.sqrt_nonneg _
  have ve : v^2 = R^2-x^2 := Real.sq_sqrt (by nlinarith)
  have yh : y ≤ v := min_le_left _ _
  have yu : y ≤ 1+u := min_le_right _ _
  have yl : 1 ≤ y := le_min (by nlinarith) (by linarith)
  have yp : 0 < y := by linarith
  have lp : 1 < x^2+y^2 := by
    rcases min_choice v (1+u) with h|h <;> change y = _ at h <;> rw [h] <;> nlinarith
  have lh : x^2+y^2 ≤ R^2 := by nlinarith
  have be : b^2=d*(2*R-d) := g.be
  have bp : 0 ≤ b := mul_nonneg rp.le sp
  have b0 : b < v := by
    unfold b;nlinarith only [g.be,ve,xp,xa,vp]
  have bz : d = 0 → b = 0 := by intro h;rw [h] at be;nlinarith
  have bu : b ≤ 1+u := by
    rcases dp.eq_or_lt with h|h
    · rw [bz h.symm];linarith
    rcases lt_or_ge d 1 with q|q
    · have e : x = 1-d := max_eq_right (by linarith)
      have e' : u = Real.sqrt (2*d-d^2) := by
        unfold u;rw [e];congr 1;ring
      rw [e'];exact (smallA R d b rl rh h q bp be).1.le
    have e : x = 0 := max_eq_left (by linarith)
    have h0 : u = 1 := by rw [e] at ue;nlinarith
    rw [h0];nlinarith [g.du,show d < R from g.du]
  have by' : b ≤ y := le_min b0.le bu
  have ax : R*C-x ≤ R-1 := by unfold d at xl;linarith
  have du : d ≤ 2 := g.du.le.trans rh
  apply g.pick (le_refl 1) g.dp rl.le xp xh yp lp lh (g.order xp yp xa by') (Or.inl (by nlinarith))
    (g.above sp xp xh by' ax du) (Or.inl (g.flat (a:=1) sp (by norm_num) (by nlinarith)))
  rcases le_or_gt v (1+u) with h|h
  · let t := Real.sqrt (R^2-1)
    have tp : 0 ≤ t := Real.sqrt_nonneg _
    have te : t^2 = R^2-1 := Real.sq_sqrt (by linarith)
    have tl : 1 ≤ t := by nlinarith
    have ty : t ≤ y := by rw [show y = v from min_eq_left h];nlinarith
    have pr := plane_cs 1 t C S
    rw [g.unit,Real.sqrt_one,mul_one,te,show (1:ℝ)^2+(R^2-1)=R^2 by ring,Real.sqrt_sq rp.le] at pr
    apply g.normal sp (show 0 < t by linarith)
    · linarith only [te,mul_le_mul_of_nonneg_left pr rp.le]
    linarith only [mul_le_mul_of_nonneg_left ty tp,mul_nonneg (sub_nonneg.mpr xh)
      (show 0 ≤ t^2-1 by nlinarith)]
  have d1 : d < 1 := by
    by_contra! q
    have e : x=0 := max_eq_left (by linarith)
    rw [e] at ue ve
    have u1 : u=1 := by nlinarith
    nlinarith
  have e : x = 1-d := max_eq_right (by linarith)
  have ey : y = 1+u := min_eq_right h.le
  have h0 : 0 ≤ (1+Real.sqrt d)^2-b*(1+Real.sqrt d)+1-(R-d) := by
    rcases dp.eq_or_lt with q|q
    · rw [bz q.symm,← q,Real.sqrt_zero];linarith
    exact (smallA R d b rl rh q d1 bp be).2
  have tq : 1 ≤ 1+Real.sqrt d := by linarith [Real.sqrt_nonneg d]
  have ty : 1+Real.sqrt d ≤ y := by
    rw [ey];rw [e] at ue;nlinarith only [d1,ue,dp,up,Real.sq_sqrt dp,Real.sqrt_nonneg d]
  apply g.normal sp (show 0 < 1+Real.sqrt d by linarith)
  · unfold b d at h0;unfold d;linarith only [h0]
  linarith only [mul_le_mul_of_nonneg_left ty (show 0 ≤ 1+Real.sqrt d by linarith),
    mul_nonneg (sub_nonneg.mpr xh) (show 0 ≤ (1+Real.sqrt d)^2-1 by nlinarith)]

#print axioms small_side
end Scene
end Piercing.Simplified

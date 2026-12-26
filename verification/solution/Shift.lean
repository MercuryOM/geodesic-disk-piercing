import Options
import LocalScalar
import HeightScalar
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}

theorem shift_sep {s e Y : ℝ} (big : 2 < R) (dp : 1 ≤ D)
    (ps : 0 < s) (se : s^2=R) (zp : 0 ≤ z) (zh : z ≤ 0.4)
    (ep : 0 ≤ e) (eh : e ≤ (0.65-1.415*z)^2/2)
    (yp : 0 ≤ Y) (yl : 0.65^2*(R+D-1) ≤ Y^2)
    (xb : x ≤ R) (yb : y ≤ 1.415*s*z) :
    D-1+x ≤ Real.sqrt ((1-D+e-x)^2+(Y-y)^2) := by
  let a := Real.sqrt (R+D-1)
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have ae : a^2=R+D-1 := Real.sq_sqrt (by linarith)
  have sa : s ≤ a := by nlinarith
  have ya : 0.65*a ≤ Y := by nlinarith
  have low : (0.65-1.415*z)*a ≤ Y-y := by
    linarith only [ya,yb,mul_le_mul_of_nonneg_right sa zp]
  have nn := mul_nonneg (show 0 ≤ 0.65-1.415*z by linarith) ap
  have le : 2*e*(R+D-1) ≤ (Y-y)^2 := by
    have t := pow_le_pow_left₀ nn low 2
    rw [mul_pow,ae] at t
    linarith only [t,mul_le_mul_of_nonneg_right eh (show 0 ≤ R+D-1 by linarith)]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [le,mul_le_mul_of_nonneg_left xb ep,sq_nonneg e]

theorem shift_cap {s e Y u : ℝ} (big : 2 < R) (rh : R ≤ 4)
    (dp : 1 ≤ D) (de : D=max 1 (0.44*R))
    (ps : 0 < s) (se : s^2=R) (zp : 0 ≤ z) (zh : z ≤ 0.4)
    (ep : 0 ≤ e) (eh : e ≤ 0.1) (ee : e=min 0.1 ((0.65-1.415*z)^2/2))
    (yp : 0 ≤ Y) (ye : Y^2=2*D-1+2*(D-1)*e-e^2)
    (_up : 0 ≤ u) (ue : u^2=2*D-1) (ay : Y ≤ a) (ah : a ≤ u+0.086*s) :
    ((1-D+e)-(1-z^2))^2+(Y-(a+s*(0.708*z-0.44*z^3)))^2 ≤ D^2 := by
  have uy : u ≤ Y+0.0051 := by
    have q : 0.99 ≤ Y := by nlinarith only [yp,ye,dp,ep,eh,mul_nonneg (sub_nonneg.mpr dp) ep]
    nlinarith only [ye,ue,ep,eh,q,mul_nonneg (sub_nonneg.mpr dp) ep]
  have sy : a ≤ Y+0.09*s := by nlinarith only [uy,ah,ps,se,big]
  obtain ⟨ch,sl⟩ := nearSlack z e zp zh ee
  have fp := (polyQ z zp (by nlinarith)).1
  have k : a+s*(0.708*z-0.44*z^3)-Y ≤ s*(0.09+0.708*z-0.44*z^3) := by linarith only [sy]
  have h := pow_le_pow_left₀ (by linarith only [ay,mul_nonneg ps.le fp]) k 2
  rw [mul_pow,se] at h
  have chord := nearChord R D z e big.le rh de ep ch
  linarith only [h,mul_le_mul_of_nonneg_left sl (show 0 ≤ R by linarith),
    mul_le_mul_of_nonneg_right chord (add_nonneg (sq_nonneg z) ep)]

namespace Scene
variable (g : Scene R C S W H V D)
include g
theorem shift (big : 2 < R) (sp : 0 ≤ S) (de : D=max 1 (0.44*R))
    {s u : ℝ} (ps : 0 < s) (se : s^2=R) (zp : 0 ≤ z) (zh : z ≤ 0.4)
    (bu : R*S ≤ 1.415*s*z) (ap : 0 ≤ a) (ae : a^2=R-1)
    (up : 0 ≤ u) (ue : u^2=2*D-1) (ah : a ≤ u+0.086*s) :
    Aux R C S V D (1-z^2) (a+s*(0.708*z-0.44*z^3)) := by
  let e := min 0.1 ((0.65-1.415*z)^2/2)
  have ep : 0 ≤ e := le_min (by norm_num) (by positivity)
  have eh : e ≤ 0.1 := min_le_left _ _
  have dp := g.dp
  let Y := Real.sqrt (2*D-1+2*(D-1)*e-e^2)
  have yp : 0 ≤ Y := Real.sqrt_nonneg _
  have ye : Y^2=2*D-1+2*(D-1)*e-e^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr dp) ep])
  obtain ⟨yl,yh⟩ := nearShift R D Y e big.le g.hi.le de ep eh ye
  have ay : Y ≤ a := by nlinarith only [yh,ap,ae]
  refine ⟨1-D+e,Y,by linarith only [ye],
    shift_cap big g.hi.le dp de ps se zp zh ep eh rfl yp ye up ue ay ah,?_⟩
  intro h hp hu
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (g.vc sp) hp) _)
  exact shift_sep big dp ps se zp zh ep (min_le_right _ _) yp yl
    ((mul_le_of_le_one_right hp g.ch).trans hu) ((mul_le_mul_of_nonneg_right hu sp).trans bu)

#print axioms shift
end Scene
end Piercing.Simplified

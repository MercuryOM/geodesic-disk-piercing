import NearNormal
import Shift
import MiddleAux
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

theorem near_aux (big : 2 < R) (sp : 0 ≤ S)
    (zp : 0 ≤ z) (zh : z^2 ≤ 1/2) (bu : R*S ≤ 1.415*Real.sqrt R*z) :
    Aux R C S V D (1-z^2) (Real.sqrt (R-1)+Real.sqrt R*(0.708*z-0.44*z^3)) := by
  let a := Real.sqrt (R-1)
  let s := Real.sqrt R
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have ae : a^2 = R-1 := Real.sq_sqrt (by linarith)
  have ps : 0 < s := Real.sqrt_pos.mpr g.rp
  have se : s^2=R := Real.sq_sqrt g.rp.le
  obtain ⟨fp,_,fh⟩ := polyQ z zp zh
  rcases g.sizes with de|⟨ds,wx,wy⟩
  · let u := Real.sqrt (2*D-1)
    have dp := g.dp
    have up : 0 ≤ u := Real.sqrt_nonneg _
    have ue : u^2=2*D-1 := Real.sq_sqrt (by linarith)
    obtain ⟨ua,ah⟩ := ground R D _ a s u big.le g.hi.le de rfl ap ae ps.le se up ue
    rcases le_or_gt z 0.4 with q|q
    · exact g.shift big sp de ps se zp q bu ap ae up ue ah
    have ud : 0.44*R ≤ D := by rw [de];exact le_max_right _ _
    have le : R*(0.88-0.44*z^2) ≤ 2*D-z^2 := by
      linarith only [mul_le_mul_of_nonneg_right ud (show 0 ≤ 2-z^2 by linarith),
        mul_le_mul_of_nonneg_right dp (sq_nonneg z)]
    have k : a+s*(0.708*z-0.44*z^3)-u ≤ s*(0.086+0.708*z-0.44*z^3) := by linarith only [ah]
    have h := pow_le_pow_left₀ (by linarith only [ua,mul_nonneg ps.le fp]) k 2
    rw [mul_pow,se] at h
    apply g.flat sp ue
    change (a+s*(0.708*z-0.44*z^3)-u)^2 ≤ _
    linarith only [h,mul_le_mul_of_nonneg_left (midSlack z q.le zh) g.rp.le,
      mul_le_mul_of_nonneg_right le (sq_nonneg z)]
  apply g.middle_aux sp big _ (Or.inl ⟨by linarith,by nlinarith,?_⟩) ds wx wy
  · change 1 ≤ a+s*_
    linarith only [show 1 ≤ a by nlinarith,mul_nonneg ps.le fp]
  change a+s*_ ≤ a+s*_
  linarith only [mul_le_mul_of_nonneg_left fh.le ps.le]

theorem near_axis (big : 2 < R) (sp : 0 ≤ S) (d : R-R*C ≤ 1/2) :
    Found R C S W H V D := by
  let z := Real.sqrt (R-R*C)
  let a := Real.sqrt (R-1)
  let s := Real.sqrt R
  let x := 1-z^2
  let y := a+s*(0.708*z-0.44*z^3)
  have ze : z^2=R-R*C := Real.sq_sqrt g.delta
  have zp : 0 ≤ z := Real.sqrt_nonneg _
  have zh := ze.trans_le d
  have ap : 0 ≤ a := Real.sqrt_nonneg _
  have ae : a^2=R-1 := Real.sq_sqrt (by linarith)
  have ps : 0 < s := Real.sqrt_pos.mpr g.rp
  have se : s^2=R := Real.sq_sqrt g.rp.le
  have be : (R*S)^2=z^2*(2*R-z^2) := by rw [ze];exact g.be
  have bu : R*S ≤ 1.415*s*z := by
    linarith only [(b_range big se ps (mul_nonneg g.rp.le sp) be zp zh).2]
  have al : 0.707*s ≤ a := by nlinarith only [ap,ae,se,big]
  have yb : R*S ≤ y := (nearAbove z a s (R*S) zp (by linarith only [zh]) ps al bu).le
  obtain ⟨fp,fh,_⟩ := polyQ z zp zh
  have yl : 1 < y := by
    unfold y;linarith only [show 1 < a by nlinarith,mul_nonneg ps.le fp]
  have yh : y ≤ a+0.346*s := by unfold y;linarith only [mul_le_mul_of_nonneg_left fh.le ps.le]
  obtain ⟨r1,r2⟩ := nearBelow R a s big.le g.hi.le ap ae ps.le se
  have xp : 0.5 ≤ x := by unfold x;linarith
  have xh : x ≤ 1 := by unfold x;nlinarith
  have xa : R*C-x=R-1 := by unfold x;linarith
  have xl : 0 ≤ x := by linarith
  have yp : 0 < y := by linarith
  have y2 := pow_le_pow_left₀ yp.le yh 2
  exact g.pick g.dp le_rfl (g.dr (by nlinarith)) xl xh yp (by nlinarith only [yl,sq_nonneg x])
    (by nlinarith only [r1,y2,xp,xh]) (g.order xl yp (by linarith) yb)
    (Or.inl (by linarith)) (g.above sp xl xh yb xa.le (by linarith))
    (Or.inl (g.near_aux big sp zp zh bu)) (g.near_normal sp big zp zh ze)

#print axioms near_axis
end Scene
end Piercing.Simplified

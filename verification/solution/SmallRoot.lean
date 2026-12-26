import Options
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

theorem tiny (rr : R^2 ≤ 2) : Found R C S W H V D := by
  have rp := g.rp
  have rl := g.lo
  have cp := g.cp
  have r2 : 1 < R^2 := by nlinarith
  by_cases h : 0 ≤ S ∧ R*C ≤ 1
  · let x := max 0 (1-R+R*C)
    let y := Real.sqrt (R^2-x^2)
    let t := Real.sqrt (R^2-1)
    have xp : 0 ≤ x := le_max_left _ _
    have xa : x < R*C := max_lt (mul_pos rp cp) (by linarith)
    have xh := xa.le.trans h.2
    have yl : 0 < R^2-x^2 := by nlinarith
    have yp : 0 < y := Real.sqrt_pos.mpr yl
    have len : y^2 = R^2-x^2 := Real.sq_sqrt yl.le
    have by' : R*S ≤ y := by nlinarith only [g.be,len,xp,xa,yp]
    have o' := g.order xp yp xa by'
    apply g.pick (le_refl 1) g.dp rl.le xp xh yp (by linarith) (by linarith) o'
      (Or.inl (by nlinarith)) (g.above h.1 xp xh by'
        (by linarith [show 1-R+R*C ≤ x from le_max_right _ _]) (by nlinarith [g.du]))
      (Or.inr (Or.inr ⟨?_,by linarith⟩))
    · have tp : 0 ≤ t := Real.sqrt_nonneg _
      have te : t^2 = R^2-1 := Real.sq_sqrt (by linarith)
      have h0 : R*(x*C+y*S) ≤ R^2 := by
        have g0 := plane_cs x y C S
        rw [len,add_sub_cancel,g.unit,Real.sqrt_one,mul_one,Real.sqrt_sq rp.le] at g0
        linarith only [mul_le_mul_of_nonneg_left g0 rp.le]
      have nn : R^2 ≠ 0 := by positivity
      refine ⟨(x-y*t)/R^2,(y+x*t)/R^2,?_,?_,?_⟩
      · field_simp
        rw [show (x-y*t)^2+(y+x*t)^2 = (x^2+y^2)*(1+t^2) by ring,len,te];ring
      · field_simp;linarith only [len]
      have c : R*((x-y*t)*C+(y+x*t)*S) ≤ R^2 := by
        linarith only [h0,mul_le_mul_of_nonneg_left o'.le (mul_nonneg rp.le tp)]
      have c' : R*((x-y*t)/R^2*C+(y+x*t)/R^2*S) ≤ 1 := by
        field_simp
        apply le_of_mul_le_mul_left _ rp
        linarith only [c]
      linarith only [c',mul_le_mul_of_nonneg_left (g.vc h.1) rp.le,h.2]
    linarith only [mul_le_mul_of_nonneg_right g.wh xp,xh,mul_nonpos_of_nonpos_of_nonneg g.down yp.le]
  let y := Real.sqrt (R^2-1)
  have yp : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have ye : y^2 = R^2-1 := Real.sq_sqrt (by linarith)
  have order : 1*S < y*C := by
    rcases lt_or_ge S 0 with ss|ss
    · rw [one_mul];exact ss.trans (mul_pos yp cp)
    have xa : 1 < R*C := lt_of_not_ge (fun a => h ⟨ss,a⟩)
    exact g.order zero_le_one yp xa (by nlinarith only [g.be,xa,ye,yp])
  apply g.pick (le_refl 1) g.dp rl.le zero_le_one le_rfl yp (by linarith)
    (by linarith) order (Or.inl (by linarith)) (Or.inl rfl)
    (Or.inr (Or.inr ⟨by linarith [g.wh,mul_nonpos_of_nonpos_of_nonneg g.down yp.le],by linarith⟩))
  let a := (1-y^2)/R^2
  let b := 2*y/R^2
  have ap : 0 ≤ a := div_nonneg (by linarith) (sq_nonneg R)
  have bp : 0 ≤ b := by unfold b;positivity
  have un : a^2+b^2=1 := by
    unfold a b;field_simp
    rw [show (1-y^2)^2+y^2*2^2=(1+y^2)^2 by ring,ye];ring
  have ae : R^2*a = 1-y^2 := mul_div_cancel₀ _ (by positivity)
  refine ⟨a,b,un,?_,?_⟩
  · unfold a b;field_simp;linarith only [ye]
  have ub : (a+W)^2+(b+H)^2 ≤ 2+2*a := by
    linarith only [un,g.axis,mul_le_mul_of_nonneg_left g.wh ap,mul_nonpos_of_nonneg_of_nonpos bp g.down]
  have pr := plane_cs (a+W) (b+H) C S
  rw [g.unit,Real.sqrt_one,mul_one] at pr
  have le : R*Real.sqrt ((a+W)^2+(b+H)^2) ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ub (sq_nonneg R),ae,ye]
  rw [g.dot];linarith only [le,mul_le_mul_of_nonneg_left pr rp.le]

#print axioms tiny
end Scene
end Piercing.Simplified

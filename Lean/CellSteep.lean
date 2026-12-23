import CellHeight
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}
variable {i j a b v w q g : ℤ}

variable {e : ℤ}

set_option maxHeartbeats 1800000 in
theorem steep (s : Local t p R C S h l c f d z U V X Y)
    (r : Window i j v w U V) (rl : un a ≤ z) (rh : z ≤ un e)
    (bd : 1+z ≤ d*un b) (ok : height t p i j a e v w b q g = true) :
    1+z ≤ d*un g := by
  obtain ⟨den,inc,o⟩ := decode_high ok
  obtain ⟨_,xh,yl,yh⟩ := coords s r
  have rp := (by norm_num : (0:ℝ) < 1.4).trans s.lo
  have yp := (add_nonneg (mul_nonneg s.vp r.ip) (mul_nonneg s.up r.vp)).trans yl
  have sp := add_pos one_pos s.zp
  have high : R*S ≤ d*Y := by
    apply Prune.height s.dp.le (mul_nonneg rp.le s.sp) sp bd
    have m1 := mul_le_mul_of_nonneg_right
      (mul_le_mul s.rb s.sb s.sp (rp.le.trans s.rb)) o.bp.le
    have m2 := mul_le_mul (show un p.v*un i+un p.u*un v ≤ Y from yl)
      (show 1+z ≤ 1+z from le_rfl) sp.le yp
    linarith only [m1,m2,o.up,mul_le_mul_of_nonneg_left rl
      (add_nonneg (mul_nonneg s.vp r.ip) (mul_nonneg s.up r.vp))]
  have pr : X*C+Y*S ≤ un q := by
    have y := mul_le_mul yh s.sb s.sp (yp.trans yh)
    have k := mul_le_mul_of_nonneg_right xh s.cp.le
    rcases le_total 0 (xHi p j v) with a|a
    · linarith only [k,y,o.qh,mul_le_mul_of_nonneg_left s.cu a]
    linarith only [k,y,o.ql,mul_le_mul_of_nonpos_left s.cl a]
  have pr' : R*(X*C+Y*S) ≤ inc := by
    apply (mul_le_mul_of_nonneg_left pr rp.le).trans
    rcases le_total 0 (un q) with p|p
    · exact (mul_le_mul_of_nonneg_right s.rb p).trans o.ih
    exact (mul_le_mul_of_nonpos_right s.ra p).trans o.il
  have ap := zero_le_one.trans s.lower
  have lower : un t.a*un t.L-1-un e ≤ R*C-1-z := by
    linarith only [rh,mul_le_mul s.ra s.cl s.l0 rp.le]
  have upper : R*C-1-z ≤ un t.b*un t.U-1-un a := by
    linarith only [rl,mul_le_mul s.rb s.cu s.cp.le (rp.le.trans s.rb)]
  have delta : den ≤ R^2-(R*C-1-z)^2 := by
    have cmp := pow_le_pow_left₀ ap s.ra 2
    rcases le_total 0 (R*C-1-z) with q|q
    · linarith only [o.jh,cmp,pow_le_pow_left₀ q upper 2]
    have b := pow_le_pow_left₀ (neg_nonneg.mpr q) (neg_le_neg lower) 2
    linarith only [o.kl,cmp,b]
  have inc' : den ≤ 2*d*(un t.b*un t.U-1-un a+inc) :=
    (delta.trans (s.tight high)).trans (mul_le_mul_of_nonneg_left
      (add_le_add upper pr') (by have := s.dp;positivity))
  have l := mul_le_mul_of_nonneg_left rh o.dp.le
  apply le_of_mul_le_mul_left _ o.dp
  linarith only [l,mul_le_mul_of_nonneg_right inc' (sp.le.trans (by linarith only [rh] : 1+z ≤ 1+un e)),
    mul_le_mul_of_nonneg_left o.result s.dp.le]

#print axioms steep
end Piercing.Cells

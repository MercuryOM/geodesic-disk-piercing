import StripBook
import StripPoint
open Set
open scoped RealInnerProductSpace
namespace Piercing.Strip

variable {t : Tile} {R C S h : ℝ}

theorem use_point (f : Fits t R C h) (ok : t.ok = true)
    (rp : 0 < R) (cp : 0 ≤ C) (sp : 0 ≤ S) (unit : C^2+S^2 = 1)
    (a : 4 < R*(1+3*C)) (b : R*(1-C) < 1.8) : Point R C S (un t.x) (un t.y) := by
  have mul := positive
  have ar : un t.a ≤ R := (div_le_iff₀ mul).mpr (by rw [mul_comm];exact f.a)
  have br : R ≤ un t.b := (le_div_iff₀ mul).mpr (by rw [mul_comm];exact f.b)
  have cl : un t.L ≤ C := (div_le_iff₀ mul).mpr (by rw [mul_comm];exact f.l)
  have cu : C ≤ un t.U := (le_div_iff₀ mul).mpr (by rw [mul_comm];exact f.u)
  have ap := show 0 < un t.a from div_pos f.pos mul
  rcases rect ok with w|w|w
  · exfalso
    exact a.not_ge ((mul_le_mul br (by linarith) (by linarith) (rp.le.trans br)).trans w)
  · exfalso
    have c1 : C ≤ 1 := by nlinarith only [unit,sq_nonneg S]
    have g := mul_le_mul_of_nonneg_left (sub_le_sub_left cu 1) ap.le
    linarith only [w,g,b,mul_le_mul_of_nonneg_right ar (sub_nonneg.mpr c1)]
  exact w.point ap ar br cl cu sp unit

#print axioms use_point
end Piercing.Strip

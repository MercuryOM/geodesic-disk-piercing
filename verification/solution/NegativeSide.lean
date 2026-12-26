import Options
import HeightScalar
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}
namespace Scene
variable (g : Scene R C S W H V D)
include g

theorem negative (rr : 2 ≤ R^2) (sn : S < 0) : Found R C S W H V D := by
  let y := Real.sqrt (R-1)
  have yp : 0 < y := Real.sqrt_pos.mpr (by linarith [g.lo])
  have ye : y^2 = R-1 := Real.sq_sqrt (by linarith [g.lo])
  have r1 : 1.414 ≤ R := by nlinarith [g.lo]
  have rp := g.rp
  have dp := g.dp
  have cp := g.cp
  have ch := g.ch
  have hi := g.hi.le
  have aux : Aux R C S V D 1 y := by
    let A := 1.2-D
    let Y := Real.sqrt (2.4*D-1.44)
    have yp' : 0 ≤ Y := Real.sqrt_nonneg _
    have y2 : Y^2 = 2.4*D-1.44 := Real.sq_sqrt (by linarith)
    have low : 0.9 ≤ Y := by nlinarith
    have az : A^2+Y^2=D^2 := by unfold A;linarith only [y2]
    have ds := g.sizes.imp_right And.left
    have pos := negRange R D Y y r1 hi ds yp.le ye yp' y2
    refine ⟨A,Y,az.le,by unfold A;linarith only [pos],?_⟩
    intro h hp hu
    have dot : D-1+A*C+Y*S ≤ 0.2 := by
      have one : 1-C ≤ -S := by nlinarith only [cp,ch,sn,g.unit]
      unfold A
      linarith only [mul_le_mul_of_nonneg_right (show D-1 ≤ 0.76 by linarith [g.bounds.1]) (sub_nonneg.mpr ch),
        mul_le_mul_of_nonpos_right low sn.le,one,ch,sn]
    apply le_trans (show D-1+h*V ≤ D-1+h by linarith only [mul_le_mul_of_nonneg_left g.vh hp])
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    linarith only [az,hu,g.bounds.2.1,congrArg (fun t => h^2*t) g.unit,mul_le_mul_of_nonneg_left dot hp]
  apply g.pick dp le_rfl (g.dr rr) zero_le_one le_rfl yp (by linarith) (by nlinarith)
    (by rw [one_mul];exact sn.trans (mul_pos yp cp)) (Or.inl (by linarith))
    (Or.inl rfl) (Or.inl aux)
  refine ⟨(2-R)/R,2*y/R,?_,?_,?_⟩
  · field_simp;linarith only [ye]
  · field_simp;linarith only [ye]
  have p0 : 0 ≤ 2*y+R*H := by
    linarith only [negLow R y r1 hi yp.le ye,mul_le_mul_of_nonneg_left g.south rp.le]
  rw [g.dot]
  field_simp
  linarith only [mul_nonpos_of_nonneg_of_nonpos p0 sn.le,
    mul_le_mul_of_nonneg_left g.wh (mul_pos rp cp).le,ch]

#print axioms negative
end Scene
end Piercing.Simplified

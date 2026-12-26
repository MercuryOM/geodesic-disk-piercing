import TurnBound
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Basis

def turn (v : Plane) := pt (-v 1) (v 0)

theorem dot_turn (u v : Plane) : ⟪u,turn v⟫ = det2 v u := by
  rw [dot_xy]
  change u 0 * (-v 1) + u 1 * v 0 = _
  unfold det2
  ring

theorem norm_turn (v : Plane) : ‖turn v‖ = ‖v‖ := by
  have e : ‖turn v‖^2 = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,dot_xy,dot_xy]
    change (-v 1)*(-v 1)+v 0*v 0 = _
    ring
  nlinarith [norm_nonneg v,norm_nonneg (turn v)]

variable {v : Plane}
theorem norm_axis (hv : ‖v‖ = 1) (a : ℝ) : ‖a • v‖^2 = a^2 := by
  rw [norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]

theorem norm_pair (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • v + b • turn v‖^2 = a^2 + b^2 := by
  rw [norm_add_sq_real,norm_axis hv,norm_axis ((norm_turn v).trans hv),real_inner_smul_left,
    real_inner_smul_right,dot_turn,det_same]
  ring

end Piercing.Basis

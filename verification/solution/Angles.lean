import Basis
import Branches
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
open Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Inside
def rad (x : ℝ) := x*(π/180)
def co (x : ℝ) := cos (rad x)
def si (x : ℝ) := sin (rad x)

variable {x y : ℝ}
theorem rad_le (h : x ≤ y) : rad x ≤ rad y := mul_le_mul_of_nonneg_right h (by positivity)
theorem rad_lt (h : x < y) : rad x < rad y := mul_lt_mul_of_pos_right h (by positivity)
@[simp] theorem rad_zero : rad 0 = 0 := by simp [rad]
@[simp] theorem rad_pi : rad 180 = π := by unfold rad;ring
@[simp] theorem co_zero : co 0 = 1 := by simp [co]
@[simp] theorem si_zero : si 0 = 0 := by simp [si]
@[simp] theorem co_neg (x : ℝ) : co (-x) = co x := by simp [co,rad]
@[simp] theorem si_neg (x : ℝ) : si (-x) = -si x := by simp [si,rad]
theorem co_abs (x : ℝ) : co |x| = co x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,co_neg]
theorem co_anti (hx : 0 ≤ x) (hy : y ≤ 180) (h : x ≤ y) : co y ≤ co x :=
  cos_le_cos_of_nonneg_of_le_pi (rad_zero ▸ rad_le hx) ((rad_le hy).trans_eq rad_pi) (rad_le h)
theorem co_small (h : |x| ≤ y) (hy : y ≤ 180) : co y ≤ co x := by
  rw [← co_abs x]
  exact co_anti (abs_nonneg _) hy h
theorem si_pos (hx : 0 < x) (hy : x < 180) : 0 < si x :=
  sin_pos_of_pos_of_lt_pi (rad_zero ▸ rad_lt hx) ((rad_lt hy).trans_eq rad_pi)
theorem si_nn (hx : 0 ≤ x) (hy : x ≤ 180) : 0 ≤ si x :=
  sin_nonneg_of_nonneg_of_le_pi (rad_zero ▸ rad_le hx) ((rad_le hy).trans_eq rad_pi)
theorem co60 : co 60 = 1/2 := by
  unfold co
  rw [show rad 60 = π/3 by unfold rad;ring,cos_pi_div_three]

end Piercing.Inside

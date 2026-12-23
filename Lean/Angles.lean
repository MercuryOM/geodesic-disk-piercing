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

set_option maxHeartbeats 1000000 in
theorem co485 : 53/80 ≤ co 48.5 := by
  have h : rad 48.5 ≤ 0.8465 := by unfold rad;linarith [pi_lt_d4]
  have e := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ rad 48.5 by unfold rad; positivity)
    (show (0.8465:ℝ) ≤ π by linarith [pi_gt_three]) h
  have hl := Real.sum_lt_cos (x := 0.8465) (by norm_num) (n := 4) (by decide) (by decide)
  apply le_trans _ e
  apply le_trans _ hl.le
  norm_num [Finset.sum_range_succ,Nat.factorial]

set_option maxHeartbeats 1000000 in
theorem co664 : 0.4 ≤ co 66.4 := by
  have h : rad 66.4 ≤ 1.159 := by unfold rad;linarith [pi_lt_d4]
  have e := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ rad 66.4 by unfold rad; positivity)
    (show (1.159:ℝ) ≤ π by linarith [pi_gt_three]) h
  have hl := Real.sum_lt_cos (x := 1.159) (by norm_num) (n := 6) (by decide) (by decide)
  apply le_trans _ e
  apply le_trans _ hl.le
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem co_chord {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : 1/2+13/80*t ≤ co (60-11.5*t) := by
  have h1 : rad 60 ∈ Icc (-(π/2)) (π/2) := by unfold rad;constructor <;> linarith [pi_pos]
  have h2 : rad 48.5 ∈ Icc (-(π/2)) (π/2) := by unfold rad;constructor <;> linarith [pi_pos]
  have h := strictConcaveOn_cos_Icc.concaveOn.2 h1 h2 (sub_nonneg.mpr hu) ht (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  have e : rad (60-11.5*t) = (1-t)*rad 60+t*rad 48.5 := by unfold rad;ring
  unfold co at *
  rw [e]
  apply le_trans _ h
  change _ ≤ (1-t)*co 60+t*co 48.5
  rw [co60]
  linarith [mul_le_mul_of_nonneg_left co485 ht]

theorem co_lip {t : ℝ} (ht : 0 ≤ t) : co (60-11.5*t) ≤ 1/2+0.201*t := by
  have h := abs_cos_sub_cos_le (rad (60-11.5*t)) (rad 60)
  rw [abs_of_nonpos (sub_nonpos.mpr (rad_le (by linarith : 60-11.5*t ≤ 60)))] at h
  have e : 11.5*(π/180) ≤ (0.201:ℝ) := by linarith [pi_lt_d4]
  change |co _ - co _| ≤ _ at h
  rw [co60] at h
  unfold rad at h
  linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right e ht]

end Piercing.Inside


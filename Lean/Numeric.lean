import StrongNumbers
import Angles
open Real
namespace Piercing.Inside
noncomputable section
def width (z : ℝ) := if z ≤ 5/16 then (60:ℝ) else 60-11.5*z

variable {z a t q : ℝ}
theorem width_spec (h : 0 < z) (hu : z ≤ 1) :
    60-11.5*z ≤ width z ∧ 48.5 ≤ width z ∧ width z ≤ 60 := by
  unfold width
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem width_num (h : 0 < z) (hu : z ≤ 1) {d : ℝ} (hd : 2.5*(1+z) ≤ d) :
    6.25-z^2 ≤ 2*min 4 d*(2.5*co (width z)-z) := by
  have pos : (0:ℝ) < 6.25-z^2 := num_pos h.le hu
  unfold width
  split
  · rename_i h'
    rw [co60]
    rcases le_total 4 d with l|l
    · rw [min_eq_left l]; nlinarith
    rw [min_eq_right l]
    nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ 1.25-z by linarith)]
  have he := co_chord h.le hu
  rcases le_total 4 d with l|l
  · rw [min_eq_left l]; nlinarith
  rw [min_eq_right l]
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ d by linarith),
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 1.25-0.59375*z by linarith)]

theorem width_weak (hz : 5/16 ≤ z) (_hu : z ≤ 1) :
    2.5*co (width z) ≤ z+0.4*(2.5+z) := by
  unfold width
  split
  · rw [co60];linarith
  linarith [co_lip (show 0 ≤ z by linarith)]

theorem reach_sq (ht : 0 ≤ t) (hz : 0 ≤ z) (hu : z ≤ 1) (hle : t ≤ z) :
    2.5 ≤ reach t z ∧
    6.25-z^2 ≤ 2*reach t z*(2.5*co (60-11.5*t)-z) := by
  have e : reach t z * den t z = num z := div_mul_cancel₀ _ (den_pos ht hu).ne'
  constructor
  · apply (le_div_iff₀ (den_pos ht hu)).mpr
    unfold den num
    nlinarith
  have h := mul_le_mul_of_nonneg_left (co_chord ht (hle.trans hu)) (reach_pos ht hz hu).le
  unfold den num at e
  linarith

theorem cap_angle (ht : 0 ≤ t) (ha : 0 ≤ a) (hq : 0 < q)
    (h : q ≤ 5.1+34.5*t+11.5*a) :
    rad q ≤ cap t a ∧ 1-co q ≤ (cap t a)^2/2 := by
  have le : rad q ≤ cap t a := by
    apply (rad_le h).trans
    unfold rad cap
    linarith only [ha,ht,pi_lt_d4,mul_le_mul_of_nonneg_right pi_lt_d4.le ht,
      mul_le_mul_of_nonneg_right pi_lt_d4.le ha]
  have h0 : 0 ≤ rad q := by unfold rad;positivity
  exact ⟨le,by unfold co; linarith only [pow_le_pow_left₀ h0 le 2,
    one_sub_sq_div_two_le_cos (x := rad q)]⟩
end
end Piercing.Inside


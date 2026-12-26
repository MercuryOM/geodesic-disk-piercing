import Fixed0
import Fixed1
import CircleScalars
open Real
namespace Piercing.Inside
variable {q x r a m : ℝ}
theorem sin_comp (x : ℝ) : si x = co (90-x) := by
  rw [co,show rad (90-x) = π/2-rad x by unfold rad;ring,cos_pi_div_two_sub];rfl

theorem sin_inc {x y : ℝ} (lo : 0 ≤ x) (hi : y ≤ 90) (h : x ≤ y) : si x ≤ si y := by
  rw [sin_comp,sin_comp]
  apply co_anti <;> linarith

theorem chord_cos (ha : 0 ≤ a) (hb : a ≤ 90) (ht : 0 ≤ x) (ht' : x ≤ 1) :
    (1-x)*co 60+x*co a ≤ co ((1-x)*60+x*a) := by
  have h1 : rad 60 ∈ Set.Icc (-(π/2)) (π/2) := by unfold rad;constructor <;> linarith [pi_pos]
  have h2 : rad a ∈ Set.Icc (-(π/2)) (π/2) := by
    constructor
    · linarith [rad_le ha,rad_zero,pi_pos]
    linarith [rad_le hb,show rad 90=π/2 by unfold rad;ring]
  have g := strictConcaveOn_cos_Icc.concaveOn.2 h1 h2 (sub_nonneg.mpr ht') ht (sub_add_cancel 1 x)
  simp only [smul_eq_mul] at g
  unfold co
  rw [show rad ((1-x)*60+x*a) = (1-x)*rad 60+x*rad a by unfold rad;ring]
  exact g

theorem varied (hl : 55.9 ≤ m) (hh : m ≤ 60) (eq : r = 5*co m) :
    1.25 ≤ r*co (60+(60-m)/2) ∧ 1 < r*co (60+2*(60-m)) := by
  let t := (60-m)*10/41
  have ht : 0 ≤ t := by unfold t;linarith
  have ht' : t ≤ 1 := by unfold t;linarith
  have g (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 90) (y z : ℝ)
      (e : (1-t)*60+t*a=y) (lo : 0.5+z ≤ co a) :
      0.5+z*t ≤ co y := by
    have h := chord_cos ha hb ht ht'
    rw [e,co60] at h
    linarith only [h,mul_le_mul_of_nonneg_right lo ht]
  have x := g 55.9 (by norm_num) (by norm_num) m 0.060 (by unfold t;ring) (by linarith [cosL559])
  have u := g 62.05 (by norm_num) (by norm_num) (60+(60-m)/2) (-0.032)
    (by unfold t;ring) (by linarith [cosL6205])
  have v := g 68.2 (by norm_num) (by norm_num) (60+2*(60-m)) (-0.129)
    (by unfold t;ring) (by linarith [cosL682])
  rw [neg_mul,← sub_eq_add_neg] at u v
  rw [eq]
  exact ⟨(thirdProd _ ht ht').trans (mul_le_mul (mul_le_mul_of_nonneg_left x (by norm_num))
    u (by linarith) (by linarith)),(fourthProd _ ht ht').trans_le (mul_le_mul
      (mul_le_mul_of_nonneg_left x (by norm_num)) v (by linarith) (by linarith))⟩

theorem middle_far (hp : 0 ≤ q) (hq : q ≤ 27.1) (ha : 60 ≤ a) (hb : a ≤ 62.05)
    (hr : 2.5 ≤ r) (ht : r ≤ 2.8) (hc : 1.25 ≤ r*co a) :
    1 < r*co (a+q/2)+4*(1-co q) := by
  have q0 : 0 ≤ rad q := by rw [← rad_zero];exact rad_le hp
  have q1 : rad q ≤ 0.48 := by
    apply (rad_le hq).trans
    unfold rad;linarith [pi_lt_d4]
  have s := sin_inc (by linarith : 0 ≤ a) (by norm_num) hb
  rw [sin_comp 62.05,show (90:ℝ)-62.05=27.95 by norm_num] at s
  have sp := si_nn (by linarith : 0 ≤ a) (by linarith)
  have rp : 0 ≤ r := by linarith
  have sc : r*si a ≤ 2.5 := by nlinarith [cosU2795]
  have b : r*co a ≤ 1.4 := by
    have q := co_anti (by norm_num : (0:ℝ) ≤ 60) (by linarith) ha
    rw [co60] at q
    linarith only [mul_le_mul_of_nonneg_left q rp,ht]
  have f : co (a+q/2) = co a*cos (rad q/2)-si a*sin (rad q/2) := by
    rw [co,show rad (a+q/2)=rad a+rad q/2 by unfold rad;ring,cos_add];rfl
  rw [f]
  have j : 1-rad q^2/2+rad q^4/24 ≥ co q := cos_le_one_sub_sq_div_two_add_pow_four _
  have l := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=rad q/2))
    (show 0 ≤ r*co a by linarith)
  have k := mul_le_mul_of_nonneg_left (Real.sin_le (by linarith : 0 ≤ rad q/2)) (mul_nonneg rp sp)
  linarith only [farTaylor _ q0 q1,hc,j,l,k,mul_le_mul_of_nonneg_right sc q0,
    mul_le_mul_of_nonneg_right b (sq_nonneg (rad q))]

theorem sin_err (h : -0.48 ≤ x) (h' : x ≤ 0.48) :
    x-0.08*x^2 ≤ sin x ∧ sin x ≤ x+0.08*x^2 := by
  rcases le_total 0 x with s|s
  · exact ⟨by linarith only [sin_ge_sub_cube s,mul_le_mul_of_nonneg_right h' (sq_nonneg x)],
      by linarith only [Real.sin_le s,sq_nonneg x]⟩
  have a := neg_nonneg.mpr s
  have b := sin_ge_sub_cube a
  have c := Real.sin_le a
  rw [sin_neg] at b c
  exact ⟨by linarith only [c,sq_nonneg x],
    by linarith only [b,mul_le_mul_of_nonneg_right h (sq_nonneg x)]⟩

set_option maxHeartbeats 600000 in
theorem first_far (hp : 0 ≤ q) (hq : q ≤ 34.5) :
    1 < 2.8*co (60+2*q/3)+4*(1-co q) := by
  let u := rad q-rad 27
  have lo : -0.48 ≤ u := by
    unfold u;have h : rad 27 ≤ 0.48 := by unfold rad;linarith [pi_lt_d4]
    linarith [rad_le hp,rad_zero]
  have hi : u ≤ 0.48 := by
    have h : rad 34.5-rad 27 ≤ 0.48 := by unfold rad;linarith [pi_lt_d4]
    unfold u;linarith [rad_le hq]
  have e : co q = co 27*cos u-si 27*sin u := by
    have a : rad q=rad 27+u := by unfold u;ring
    rw [co,a,cos_add];rfl
  have t : co (60+2*q/3) = co 78*cos (2*u/3)-si 78*sin (2*u/3) := by
    rw [co,show rad (60+2*q/3)=rad 78+2*u/3 by unfold u rad;ring,cos_add];rfl
  have s27 : si 27 = co 63 := by rw [sin_comp];norm_num
  have s78 : si 78 = co 12 := by rw [sin_comp];norm_num
  rw [s27] at e
  rw [s78] at t
  have top : cos u ≤ 1-0.49*u^2 := by
    have h : u^2 ≤ 0.24 := by nlinarith
    linarith only [cos_le_one_sub_sq_div_two_add_pow_four u,
      mul_le_mul_of_nonneg_right h (sq_nonneg u)]
  have a : co q ≤ co 27-co 63*u-0.39*u^2 := by
    linarith only [e,mul_le_mul_of_nonneg_left top (show 0 ≤ co 27 by linarith [cosL27]),
      mul_le_mul_of_nonneg_left (sin_err lo hi).1 (show 0 ≤ co 63 by linarith [cosL63]),
      mul_le_mul_of_nonneg_right cosL27.le (sq_nonneg u),
      mul_le_mul_of_nonneg_right cosU63.le (sq_nonneg u),sq_nonneg u]
  have b : co 78-co 12*(2*u/3)-0.09*u^2 ≤ co (60+2*q/3) := by
    have k := (sin_err (x:=2*u/3) (by linarith) (by linarith)).2
    linarith only [t,mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=2*u/3))
        (show 0 ≤ co 78 by linarith [cosL78]),
      mul_le_mul_of_nonneg_left k (show 0 ≤ co 12 by linarith [cosL12]),
      mul_le_mul_of_nonneg_right cosU78.le (sq_nonneg u),
      mul_le_mul_of_nonneg_right cosU12.le (sq_nonneg u),sq_nonneg u]
  have w := qTangent u (4*co 63-2.8*co 12*2/3)
    (by linarith [cosL63,cosU12]) (by linarith [cosU63,cosL12])
  linarith only [a,b,w,cosL78,cosU27,sq_nonneg u]
#print axioms varied
#print axioms middle_far
#print axioms first_far
end Piercing.Inside

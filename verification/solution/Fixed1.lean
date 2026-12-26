import Angles
open Real
namespace Piercing.Inside
set_option maxHeartbeats 1800000

theorem cosL731 : 0.29 < co 73.1 := by
  have h : rad 73.1 ≤ (2296504483/1800000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (2296504483/1800000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL756 : 0.248 < co 75.6 := by
  have h : rad 75.6 ≤ (65973453/50000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (65973453/50000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL682 : 0.371 < co 68.2 := by
  have h : rad 68.2 ≤ (1071283213/900000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (1071283213/900000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL6205 : 0.468 < co 62.05 := by
  have h : rad 62.05 ≤ (3898716913/3600000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (3898716913/3600000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL27 : 0.89100 < co 27 := by
  have h : rad 27 ≤ (9424779/20000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (9424779/20000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosU27 : co 27 < 0.89101 := by
  have h : (1178097/2500000) ≤ rad 27 := by unfold rad;linarith [pi_gt_d6]
  apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by unfold rad;linarith [pi_pos]) h)
  apply lt_of_le_of_lt (Real.cos_le_sum (1178097/2500000) (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL63 : 0.45398 < co 63 := by
  have h : rad 63 ≤ (21991151/20000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (21991151/20000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosU63 : co 63 < 0.45400 := by
  have h : (2748893/2500000) ≤ rad 63 := by unfold rad;linarith [pi_gt_d6]
  apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by unfold rad;linarith [pi_pos]) h)
  apply lt_of_le_of_lt (Real.cos_le_sum (2748893/2500000) (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL12 : 0.97814 < co 12 := by
  have h : rad 12 ≤ (3141593/15000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (3141593/15000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosU12 : co 12 < 0.97816 := by
  have h : (392699/1875000) ≤ rad 12 := by unfold rad;linarith [pi_gt_d6]
  apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by unfold rad;linarith [pi_pos]) h)
  apply lt_of_le_of_lt (Real.cos_le_sum (392699/1875000) (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL415 : 0.748 < co 41.5 := by
  have h : rad 41.5 ≤ (260752219/360000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (260752219/360000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosU555 : co 55.5 < 0.567 := by
  have h : (14529863/15000000) ≤ rad 55.5 := by unfold rad;linarith [pi_gt_d6]
  apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by unfold rad;linarith [pi_pos]) h)
  apply lt_of_le_of_lt (Real.cos_le_sum (14529863/15000000) (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosU2795 : co 27.95 < 0.89 := by
  have h : (219518741/450000000) ≤ rad 27.95 := by unfold rad;linarith [pi_gt_d6]
  apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by unfold rad;linarith [pi_pos]) h)
  apply lt_of_le_of_lt (Real.cos_le_sum (219518741/450000000) (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]
end Piercing.Inside

import Angles
open Real
namespace Piercing.Inside
set_option maxHeartbeats 1800000

theorem cosL485 : 0.6625 < co 48.5 := by
  have h : rad 48.5 ≤ (304734521/360000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (304734521/360000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL559 : 0.560 < co 55.9 := by
  have h : rad 55.9 ≤ (1756150487/1800000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (1756150487/1800000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL22 : 0.927 < co 22 := by
  have h : rad 22 ≤ (34557523/90000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (34557523/90000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL32 : 0.848 < co 32 := by
  have h : rad 32 ≤ (3141593/5625000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (3141593/5625000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL345 : 0.824 < co 34.5 := by
  have h : rad 34.5 ≤ (72256639/120000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (72256639/120000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL78 : 0.20791 < co 78 := by
  have h : rad 78 ≤ (40840709/30000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (40840709/30000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosU78 : co 78 < 0.20792 := by
  have h : (5105087/3750000) ≤ rad 78 := by unfold rad;linarith [pi_gt_d6]
  apply lt_of_le_of_lt (cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by unfold rad;linarith [pi_pos]) h)
  apply lt_of_le_of_lt (Real.cos_le_sum (5105087/3750000) (n := 7) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL83 : 0.121 < co 83 := by
  have h : rad 83 ≤ (260752219/180000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (260752219/180000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL51 : 0.6293 < co 51 := by
  have h : rad 51 ≤ (53407081/60000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (53407081/60000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL53 : 0.6018 < co 53 := by
  have h : rad 53 ≤ (166504429/180000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (166504429/180000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem cosL711 : 0.311 < co 71.1 := by
  have h : rad 71.1 ≤ (248185847/200000000) := by unfold rad;linarith [pi_lt_d6]
  apply lt_of_lt_of_le _ (cos_le_cos_of_nonneg_of_le_pi (by unfold rad; positivity) (by linarith [pi_gt_three]) h)
  apply lt_of_le_of_lt _ (Real.sum_lt_cos (x := (248185847/200000000)) (by norm_num) (n := 6) (by decide) (by decide))
  norm_num [Finset.sum_range_succ,Nat.factorial]
end Piercing.Inside

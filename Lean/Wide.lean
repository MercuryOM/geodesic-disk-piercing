import WitnessGap
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a u e : Plane} {F : Plane → Plane}
  {r s ρ k b B : ℝ}

theorem Radial.ball_miss (hF : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    (ha : a ∈ P) (hdir : F a = d P o a • u) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (cl : Clearance P o ρ B) (hs : 0 ≤ s) (hsB : s ≤ B)
    (hb : 0 < b) (hbB : b ≤ B) (hd : b ≤ d P o a) (hr : 0 ≤ r)
    (hz : d P o a-r ≤ b) (miss : o+s • e ∉ geoDisk P a r) :
    2*b*(s*⟪u,e⟫-(d P o a-r)) < s^2-(d P o a-r)^2 := by
  by_contra! h
  apply miss
  apply hF.far_hit hp ho ha hdir hb hd _ hr
  · apply visible_iff.mpr
    apply Subset.trans _ cl.inner
    apply (convex_closedBall o B).segment_subset
    · rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,
        Real.norm_eq_abs,abs_of_pos hb]
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,
      Real.norm_eq_abs,abs_of_nonneg hs]
  · rw [dist_add_left,dist_eq_norm]
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hz)
    rw [norm_sub_sq_real,Grid.norm_axis hu,Grid.norm_axis he,real_inner_smul_left,
      real_inner_smul_right]
    linarith only [h]
  intro t ht htb
  apply cl.open_ball
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,
    abs_of_nonneg ht]
  exact htb.trans_le hbB

theorem OffAxis.wide (off : OffAxis P o a u e r ρ k s) (hk : 1/4 ≤ k)
    (hk1 : k < 1/3) (hs : s*k = ρ) (hρ : 0 < ρ)
    (hz : 0 < d P o a-r) (hz1 : d P o a-r ≤ ρ)
    (hF : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    (ha : a ∈ P) (hdir : F a = d P o a • u) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (cl : Clearance P o ρ B) (hsB : s ≤ B) (hr : 0 ≤ r) :
    d P o a < s ∧ 2*k*⟪u,e⟫*d P o a < ρ+(d P o a-r) := by
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := pos_of_mul_pos_left (hs.trans_gt hρ) hk0.le
  have hs1 : 2*ρ ≤ s := by linarith only [hs,mul_lt_mul_of_pos_left hk1 hs0,hρ]
  have pr : s/2+(d P o a-r) < s*⟪u,e⟫ := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1-k)*k by
      exact mul_nonneg (by linarith) hk0.le)
    have hh := off.angle
    rw [← hs] at hh
    linarith only [hh,
      mul_nonneg (sub_nonneg.mpr hk) (mul_pos hs0 hk0).le,
      mul_nonneg (sq_nonneg k) hz.le,hρ,hs]
  have small : d P o a < s := by
    by_contra! hn
    have h := hF.ball_miss hp ho ha hdir hu he cl hs0.le hsB hs0 hsB hn hr
      (by linarith) off.missed
    linarith only [h,mul_lt_mul_of_pos_left pr hs0,sq_nonneg (d P o a-r)]
  have h := hF.ball_miss hp ho ha hdir hu he cl hs0.le hsB
    (show 0 < d P o a by linarith) (small.le.trans hsB) le_rfl hr (by linarith) off.missed
  refine ⟨small,?_⟩
  apply lt_of_mul_lt_mul_left _ hs0.le
  have low : 0 ≤ s-2*k*d P o a := by
    linarith only [hs1,hs,mul_lt_mul_of_pos_left small hk0]
  linarith only [mul_lt_mul_of_pos_left h hk0,mul_nonneg low hz.le,
    mul_nonneg hk0.le (sq_nonneg (d P o a-r)),congrArg (fun x => s*x) hs]

#print axioms OffAxis.wide
end Piercing


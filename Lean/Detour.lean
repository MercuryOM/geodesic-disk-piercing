import WideLimit
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a u e : Plane} {F : Plane → Plane}
  {r s ρ k b B l : ℝ}

theorem Radial.detour_miss (hF : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    (ha : a ∈ P) (hdir : F a = d P o a • u) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (cl : Clearance P o ρ B) (hs : Visible P o (o+s • e)) (hs0 : 0 < s)
    (hl : 0 ≤ l) (hls : l ≤ s) (hlB : l ≤ B) (hb : 0 < b) (hbB : b ≤ B)
    (hd : b ≤ d P o a) (hr : 0 ≤ r) (hz : d P o a-r+0.6*ρ ≤ b)
    (hext : s-l ≤ 0.6*ρ) (miss : o+s • e ∉ geoDisk P a r) :
    2*b*(l*⟪u,e⟫-(d P o a-r+0.6*ρ)) < l^2-(d P o a-r+0.6*ρ)^2 := by
  by_contra! h
  have hi : ∀ t : ℝ, 0 ≤ t → t < b → o+t • u ∈ interior P := by
    intro t ht htb
    apply cl.open_ball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,
      abs_of_nonneg ht]
    exact htb.trans_le hbB
  obtain ⟨hq,_,eq⟩ := hF.truncate hp ho ha hdir hb hd hi
  have hseg : Visible P (o+b • u) (o+l • e) := by
    apply visible_iff.mpr
    apply Subset.trans _ cl.inner
    apply (convex_closedBall o B).segment_subset
    · rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,
        Real.norm_eq_abs,abs_of_pos hb]
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,
      Real.norm_eq_abs,abs_of_nonneg hl]
  have hm : o+l • e ∈ P := by simpa using hseg end_mem
  have ht : o+s • e ∈ P := by simpa using hs end_mem
  have hv : Visible P (o+l • e) (o+s • e) := by
    have hI : l/s ∈ timeSet := ⟨div_nonneg hl hs0.le,(div_le_one hs0).mpr hls⟩
    have h1 := (convex_segment o (o+s • e)).segment_subset
      (line_between o (o+s • e) hI).mem_segment (right_mem_segment ℝ _ _)
    have h2 := visible_iff.mpr (h1.trans (visible_iff.mp hs))
    rwa [linePt,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hs0.ne'] at h2
  have hf : d P (o+b • u) (o+l • e) ≤ b-(d P o a-r+0.6*ρ) := by
    rw [hseg.eq_dist,dist_add_left,dist_eq_norm]
    apply le_of_sq_le_sq _ (sub_nonneg.mpr hz)
    rw [norm_sub_sq_real,Grid.norm_axis hu,Grid.norm_axis he,real_inner_smul_left,
      real_inner_smul_right]
    linarith only [h]
  have tr1 := d_triangle hp ha hq hm
  have tr2 := d_triangle hp ha hm ht
  rw [hv.eq_dist,dist_add_left,dist_comm,dist_eq_norm,← sub_smul,norm_smul,he,
    mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hls)] at tr2
  rw [d_symm P a (o+b • u)] at tr1
  apply miss
  exact (disk_iff hp ha hr).mpr ⟨ht,by linarith only [eq,hf,tr1,tr2,hext]⟩

end Piercing

import Sector
open Set Filter NormedSpace
open scoped RealInnerProductSpace Topology
namespace Piercing
variable {P : Set Plane} {o c b u v e : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {r s : ℝ}

/-- All closed short-arc directions have visible crossings, even when a
    vertex lies on the ray. Select a limit inside the compact visible set. -/
theorem Sweep.limit_ray (H : Sweep P o c b u v r s F f) (hd : 0 < det2 u v)
    (he : ‖e‖ = 1) (hfan : InFan u v e) :
    ∃ a ∈ timeSet, ∃ t : ℝ, 0 < t ∧ Visible P o (f a) ∧ f a-o = t • e := by
  have hp := H.region
  have hF := H.radial
  have hf := H.path
  have hc := hf.continuous hp
  let T := {t ∈ timeSet | d P o (f t) ≤ dist o (f t)}
  have hT : IsCompact T := by
    have hcl : IsClosed T := isClosed_Icc.isClosed_le
      ((continuous_distance hp H.base).comp hc hf.inside)
      ((show Continuous (fun y : Plane => dist o y) by fun_prop).comp_continuousOn hc)
    exact isCompact_Icc.of_isClosed_subset hcl fun _ h => h.1
  have hne (a : ℝ) (ha : a ∈ timeSet) : F (f a) ≠ 0 := by
    intro hz
    have h := H.positive.trans_le (H.project ha).1
    rw [hz,inner_zero_right] at h
    exact lt_irrefl _ h
  let g := fun a => NormedSpace.normalize (F (f a))
  have cg : ContinuousOn g timeSet := by
    have cg' := hF.along_geodesic hp H.base hf
    exact (cg'.norm.inv₀ (fun a ha => norm_ne_zero_iff.mpr (hne a ha))).smul cg'
  have hclosed := (hT.image_of_continuousOn (cg.mono (fun _ h => h.1))).isClosed
  obtain ⟨V,hV⟩ := corners_exist hp
  have en : e ≠ 0 := by intro h; simp [h] at he
  obtain ⟨w,hw,fw,ht⟩ : ∃ w, ‖w‖ = 1 ∧ InFan u v w ∧ det2 e w ≠ 0 := by
    rcases fan_transverse hd en hfan with a|a
    · exact ⟨u,H.unitU,InFan.left _ _,a⟩
    · exact ⟨v,H.unitV,InFan.right _ _,a⟩
  have hx : NormedSpace.normalize e ∈ g '' T := by
    apply hclosed.mem_of_tendsto (perturb_limit en w)
    filter_upwards [perturb_ordinary hV.1 o hw ht,self_mem_nhdsWithin] with t ord ht'
    have hm : InFan u v (e+t • w) := by simpa using hfan.mix fw zero_le_one (le_of_lt ht')
    have hn : e+t • w ≠ 0 := by
      intro h
      have a : e = -t • w := by rw [neg_smul];exact eq_neg_of_add_eq_zero_left h
      apply ht
      rw [a,det_smul_l,det_same,mul_zero]
    let p := NormedSpace.normalize (e+t • w)
    have hu : ‖p‖ = 1 := norm_normalize hn
    have hfp : InFan u v p := hm.smul (inv_nonneg.mpr (norm_nonneg _))
    have pos := fan_positive H.unitU H.unitV H.not_antipodal hfp
      (by intro h; simp [h] at hu)
    obtain ⟨hl,hr⟩ := (fan_iff hd).mp hfp
    obtain ⟨a,ha,l,hL,vis,eq,_⟩ := H.crossing hV hu ord pos
      (by rw [det_flip]; exact neg_nonpos.mpr hl) hr
    refine ⟨a,⟨ha,vis.eq_dist.le⟩,?_⟩
    change NormedSpace.normalize (F (f a)) = p
    rw [hF.direct (hf.inside ha) vis,eq,NormedSpace.normalize,norm_smul,hu,mul_one,
      Real.norm_eq_abs,abs_of_pos hL,inv_smul_smul₀ hL.ne']
  rw [NormedSpace.normalize,he,inv_one,one_smul] at hx
  obtain ⟨a,⟨ha,hm⟩,eq⟩ := hx
  have vis := (visible_eq hp H.base (hf.inside ha)).mpr
    (hm.antisymm (euclidean_le hp H.base (hf.inside ha)))
  exact ⟨a,ha,‖F (f a)‖,norm_pos_iff.mpr (hne a ha),vis,
    by rw [← hF.direct (hf.inside ha) vis,← eq]; exact (norm_smul_normalize _).symm⟩

#print axioms Sweep.limit_ray
end Piercing


import Guard
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {u v w e : Plane}

theorem dnegR (u v : Plane) : det2 u (-v) = -det2 u v := by
  simp only [det2,PiLp.neg_apply];ring
theorem dnegL (u v : Plane) : det2 (-u) v = -det2 u v := by
  rw [det_flip,dnegR,det_flip v u,neg_neg]

theorem InFan.swap (h : InFan u v e) : InFan v u e :=
  (InFan.right _ _).nest (InFan.left _ _) h

theorem opposed_fan (hd : 0 < det2 u v) (hf : InFan u v (-w)) :
    0 ≤ det2 w u ∧ 0 ≤ det2 v w := by
  have h := (fan_iff hd).mp hf
  rwa [dnegR,dnegL,← det_flip w u,← det_flip v w] at h

theorem strict_fan (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hd : det2 u v ≠ 0) (hf : InFan u v (-w)) (hne : w+u ≠ 0) :
    det2 w u ≠ 0 := by
  obtain ⟨a,b,ha,_,h⟩ := hf
  intro he
  have hb : b = 0 := by
    rw [det_flip,neg_eq_zero] at he
    have eq : det2 u (-w) = 0 := by rw [dnegR,he,neg_zero]
    rw [h,det_mix,det_same,mul_zero,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_right hd
  rw [hb,zero_smul,add_zero] at h
  have hn := congrArg norm h
  rw [norm_neg,hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,hu,mul_one] at hn
  rw [← hn,one_smul] at h
  exact hne (by rw [← h,add_neg_cancel])

theorem guarded_choice (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hd : 0 < det2 u v) (hne : w+u ≠ 0) (hne' : w+v ≠ 0) (hf : InFan u v (-w))
    (he : InFan u v (-e)) :
    (det2 w u ≠ 0 ∧ InFan w u e) ∨ (det2 w v ≠ 0 ∧ InFan w v e) := by
  obtain ⟨h1,h2⟩ := opposed_fan hd hf
  obtain ⟨h3,h4⟩ := opposed_fan hd he
  rcases le_total 0 (det2 w e) with k|k
  · have n := strict_fan hu hw hd.ne' hf hne
    exact .inl ⟨n,(fan_iff (h1.lt_of_ne n.symm)).mpr ⟨k,h3⟩⟩
  have n := strict_fan hv hw (by rw [det_flip];exact neg_ne_zero.mpr hd.ne') hf.swap hne'
  have hn : 0 < det2 v w := h2.lt_of_ne (by rw [det_flip,ne_eq,eq_comm,neg_eq_zero];exact n)
  exact .inr ⟨n,((fan_iff hn).mpr ⟨h4,by rw [det_flip];exact neg_nonneg.mpr k⟩).swap⟩

def PlanGap (P : Set Plane) (o u v : Plane) (ρ : ℝ) :=
  ∃ (e : Plane) (a : ℝ), ‖e‖ = 1 ∧ InFan u v (-e) ∧ 0 < a ∧ a ≤ 1 ∧
    1 ≤ 2*a-⟪u,e⟫ ∧ 1 ≤ 2*a-⟪v,e⟫ ∧ Guard P o e u ρ a ∧ Guard P o e v ρ a

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ : ℝ} {F : Plane → Plane}

theorem Minimum.of_plan (m : Minimum P c R o ρ) (hF : Radial P o F)
    (a : u ∈ activeSet P c R o ρ F) (b : v ∈ activeSet P c R o ρ F)
    (hd : 0 < det2 u v) (plan : PlanGap P o u v ρ) : GapPoint P c R o F u v := by
  obtain ⟨e,t,he,ef,ht,ht1,hu,hv,gu,gv⟩ := plan
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨s,hs⟩ := clip_exists m.region m.origin e (div_pos m.positive ht).le
  refine ⟨o+s • e,by simpa using hs.visible end_mem,?_⟩
  intro k w h hw hdir hf
  obtain ⟨f,hf1⟩ := hi.target_sweep m hF h hw hdir
  obtain ⟨g,hf2⟩ := hj.target_sweep m hF h hw hdir
  have hr := m.positive.le.trans (m.radii k)
  have hz := m.bound k
  rw [d_symm] at hz
  rcases guarded_choice hi.2.1 hj.2.1 hw hd hf1.not_antipodal hf2.not_antipodal hf ef with h'|h'
  · exact hf1.guarded m.positive hr hz hi.1 h'.1 he h'.2 ht ht1 hu gu hs h
  exact hf2.guarded m.positive hr hz hj.1 h'.1 he h'.2 ht ht1 hv gv hs h

#print axioms Minimum.of_plan
end Piercing


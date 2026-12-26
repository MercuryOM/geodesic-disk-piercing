import GuardDirect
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

end Piercing

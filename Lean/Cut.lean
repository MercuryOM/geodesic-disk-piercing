import Wings
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o u v e j f : Plane} {ρ c L D : ℝ}

theorem PlanGap.swap (h : PlanGap P o v u ρ) : PlanGap P o u v ρ := by
  obtain ⟨e,t,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  exact ⟨e,t,h1,h2.swap,h3,h4,h6,h5,h8,h7⟩

theorem cut_plan (hd : 0 < det2 u v) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : Wing u v e c L) (k : Wing v u f c L)
    (hρ : 0 < ρ) (hc3 : 1 ≤ 3*c) (hc1 : c ≤ 1)
    (hj : ‖j‖ = 1) (cut : CutRay P o j D) (cost : D*L ≤ 2*ρ)
    (outside : ¬ InFan u v j) : PlanGap P o u v ρ := by
  have a := neg_of_mul_neg_left h.transverse hd.le
  have hd' : det2 v u < 0 := by rw [det_flip];linarith
  have b : 0 < det2 f u := pos_of_mul_neg_left k.transverse hd'.le
  have hc : 0 < c := by linarith
  by_contra hn
  have side1 (y : 0 ≤ det2 v j) : 0 < det2 e j := by
    by_contra! hm
    have hv' : 0 < det2 v e := by rw [det_flip];linarith
    have hf : InFan v e j := (fan_iff hv').mpr ⟨y,by rw [det_flip];linarith⟩
    exact hn (h.side hρ hc hc1 hj cut cost hf.swap hu hc3)
  have side2 (x : 0 ≤ det2 j u) : 0 < det2 j f := by
    by_contra! hm
    have hf : InFan f u j := (fan_iff b).mpr ⟨by rw [det_flip];linarith,x⟩
    exact hn (k.side hρ hc hc1 hj cut cost hf hv hc3).swap
  have x : 0 ≤ det2 j u := by
    by_contra! h0
    have y : 0 ≤ det2 v j := by
      by_contra! h1
      exact outside ((fan_iff hd).mpr ⟨by rw [det_flip];linarith,by rw [det_flip];linarith⟩)
    obtain ⟨p,q,hp,hq,he⟩ := h.fan
    have h1 := side1 y
    have h2 := det_mix j u v p q
    rw [← he,dnegR,det_flip j e,det_flip j v] at h2
    linarith only [h1,h2,mul_nonpos_of_nonneg_of_nonpos hp h0.le,mul_nonneg hq y]
  have y : 0 ≤ det2 v j := by
    by_contra! h0
    obtain ⟨p,q,hp,hq,he⟩ := k.fan
    have h1 := side2 x
    have h2 := det_mix j v u p q
    rw [← he,dnegR,det_flip j v] at h2
    linarith only [h1,h2,mul_nonpos_of_nonneg_of_nonpos hp h0.le,mul_nonneg hq x]
  have p := side1 y
  have q := side2 x
  have pv := turn_bound h.unit hj (mul_neg_of_neg_of_pos a p)
    (by rw [det_flip j v,det_flip j e,neg_mul_neg];exact mul_nonneg y p.le)
  have pu := turn_bound k.unit hj
    (mul_neg_of_pos_of_neg b (by rw [det_flip f j];linarith)) (mul_nonneg x q.le)
  have m := h.middle hc hc1 hj cut cost pv
  have n := k.middle hc hc1 hj cut cost pu
  have fan : InFan u v (-j) := by
    rw [fan_iff hd,dnegR,dnegL,← det_flip j u,← det_flip v j]
    exact ⟨x,y⟩
  exact hn ⟨j,c,hj,fan,hc,hc1,n.1,m.1,n.2,m.2⟩

theorem cut_exterior {y : Plane} (hy : y ∉ P) (ho : o ∈ P) :
    CutRay P o (unitDir o y) (dist o y) := by
  have ne : y ≠ o := fun h => hy (h.symm ▸ ho)
  intro l hl h
  by_contra! hn
  apply hy
  have hs : dist o y/l ∈ timeSet :=
    ⟨div_nonneg dist_nonneg hl.le,(div_le_one hl).mpr hn.le⟩
  have eq := ray_point hl (add_sub_cancel_left o (l • unitDir o y)) (dir_mul ne).symm
  exact eq.symm ▸ h hs

#print axioms cut_plan
end Piercing

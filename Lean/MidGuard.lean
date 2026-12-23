import SweepData
open Set
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {P : Set Plane} {o u v e j f : Plane} {ρ c L D m : ℝ}
structure Wing (u v e : Plane) (c L m : ℝ) : Prop where
  unit : ‖e‖ = 1
  fan : InFan u v (-e)
  near : ⟪u,e⟫ = -c
  far : ⟪v,e⟫ ≤ -m
  transverse : det2 e v * det2 u v < 0
  cost : ‖(2*c) • e + u + v‖ ≤ L

def PlanGap (P : Set Plane) (o u v : Plane) (ρ c m : ℝ) :=
  ∃ e : Plane, ‖e‖ = 1 ∧ InFan u v (-e) ∧ 
    m ≤ -⟪u,e⟫ ∧ m ≤ -⟪v,e⟫ ∧ Guard P o e u ρ c ∧ Guard P o e v ρ c

theorem Wing.side (h : Wing u v e c L m) (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hj : ‖j‖ = 1) (cut : CutRay P o j D) (cost : D*L ≤ 2*ρ)
    (fan : InFan e v j) (hu : ‖u‖ = 1) (hc3 : m ≤ c) : PlanGap P o u v ρ c m := by
  have hn : ‖(2*c) • e + u‖ ≤ 1 := by
    have a := norm_add_sq_real ((2*c) • e) u
    rw [Grid.norm_axis h.unit,hu,real_inner_smul_left,real_inner_comm u e,h.near] at a
    nlinarith only [a]
  have hne : det2 e v ≠ 0 := left_ne_zero_of_mul h.transverse.ne
  have hL := (norm_nonneg _).trans h.cost
  refine ⟨e,h.unit,h.fan,?_,by linarith only [h.far],
    guard_direct h.unit hρ hc hc1 (by rw [h.near,neg_neg]),
    j,(2*c) • e + u,hj,fan,.inr hne,hn,?_,cut.bound cost hL ?_⟩
  · rw [h.near];linarith only [hc3]
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit,h.near];linarith
  have t := real_inner_le_norm ((2*c) • e + u + v) j
  rw [hj,mul_one] at t
  exact t.trans h.cost

theorem Wing.middle (h : Wing u v e c L m) (hc : 0 < c) (hc1 : c ≤ 1)
    (hj : ‖j‖ = 1) (cut : CutRay P o j D) (cost : D*L ≤ 2*ρ)
    (hproj : ⟪v,j⟫ ≤ ⟪v,e⟫) : m ≤ -⟪v,j⟫ ∧ Guard P o j v ρ c := by
  refine ⟨by linarith only [hproj,h.far],j,c • j,hj,InFan.left _ _,.inl rfl,?_,?_,
    cut.bound cost ((norm_nonneg _).trans h.cost) ?_⟩
  · rw [norm_smul,hj,Real.norm_eq_abs,abs_of_pos hc,mul_one];exact hc1
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,hj];simp
  have t := real_inner_le_norm ((2*c) • e + u + v) e
  rw [h.unit,mul_one] at t
  have hh := t.trans h.cost
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit,h.near] at hh
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hj]
  linarith only [hh,hproj]

theorem PlanGap.swap (h : PlanGap P o v u ρ c m) : PlanGap P o u v ρ c m := by
  obtain ⟨e,h1,h2,h5,h6,h7,h8⟩ := h
  exact ⟨e,h1,h2.swap,h6,h5,h8,h7⟩

theorem cut_plan (hd : 0 < det2 u v) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : Wing u v e c L m) (k : Wing v u f c L m)
    (hρ : 0 < ρ) (hc : 0 < c) (hc3 : m ≤ c) (hc1 : c ≤ 1)
    (hj : ‖j‖ = 1) (cut : CutRay P o j D) (cost : D*L ≤ 2*ρ)
    (outside : ¬ InFan u v j) : PlanGap P o u v ρ c m := by
  have a := neg_of_mul_neg_left h.transverse hd.le
  have hd' : det2 v u < 0 := by rw [det_flip];linarith
  have b : 0 < det2 f u := pos_of_mul_neg_left k.transverse hd'.le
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
  exact hn ⟨j,hj,fan,n.1,m.1,n.2,m.2⟩

end Piercing.Mid

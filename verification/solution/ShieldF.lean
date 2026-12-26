import CutExterior
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o u v e j f n : Plane} {ρ c D : ℝ}

def PlanGap (P : Set Plane) (o u v : Plane) (ρ : ℝ) :=
  ∃ (e : Plane) (a : ℝ), ‖e‖ = 1 ∧ InFan u v (-e) ∧ a = 0.4 ∧ a ≤ 1 ∧
    ⟪u,e⟫ ≤ 0 ∧ ⟪v,e⟫ ≤ 0 ∧ Guard P o e u ρ a ∧ Guard P o e v ρ a

theorem PlanGap.swap (h : PlanGap P o v u ρ) : PlanGap P o u v ρ := by
  obtain ⟨e,t,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  exact ⟨e,t,h1,h2.swap,h3,h4,h6,h5,h8,h7⟩

structure Shield (u v e f n : Plane) (c : ℝ) : Prop where
  unit : ‖e‖ = 1
  fan : InFan u v (-e)
  near : ⟪u,e⟫ = -c
  far : ⟪v,e⟫ ≤ 0
  short : ‖n‖ ≤ 1
  start : c ≤ ⟪n,e⟫
  finish : c ≤ ⟪n,f⟫

theorem Shield.arc (h : Shield u v e f n c) (hf : ‖f‖ = 1) (hj : ‖j‖ = 1)
    (hc : 0 ≤ c) (fan : InFan e f j) : c ≤ ⟪n,j⟫ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := fan
  have l := norm_add_le (a • e) (b • f)
  rw [hj,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb,h.unit,hf] at l
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left l hc,mul_le_mul_of_nonneg_left h.start ha,
    mul_le_mul_of_nonneg_left h.finish hb]

theorem CutRay.projection (cut : CutRay P o j D) (hp : 0 < ρ)
    (h : D*⟪n+v,j⟫ ≤ 2*ρ) :
    ∀ l : ℝ, 0 < l → Visible P o (o+l • j) → l*⟪n+v,j⟫ ≤ 2*ρ := by
  intro l hl hv
  rcases le_total 0 ⟪n+v,j⟫ with a|a
  · exact (mul_le_mul_of_nonneg_right (cut l hl hv) a).trans h
  exact (mul_nonpos_of_nonneg_of_nonpos hl.le a).trans (by linarith)

theorem Shield.test (h : Shield u v e f n c) (hp : 0 < ρ)
    (hc : c = 0.4) (hc1 : c ≤ 1) (hj : ‖j‖ = 1) (cut : CutRay P o j D)
    (cost : D*⟪n+v,j⟫ ≤ 2*ρ) (hd : det2 e v ≠ 0) (fan : InFan e v j) :
    PlanGap P o u v ρ := by
  have hc0 : 0 < c := by linarith
  refine ⟨e,c,h.unit,h.fan,hc,hc1,?_,h.far,
    guard_direct h.unit hp hc0 hc1 (by rw [h.near,neg_neg]),
    j,n,hj,fan,.inr hd,h.short,h.start,cut.projection hp cost⟩
  rw [h.near];linarith

theorem shield_plan {p : Plane}
    (a : Shield u v e f n c) (b : Shield v u f e p c)
    (hd : 0 < det2 u v) (dv : 0 < det2 v e) (du : 0 < det2 f u) (de : 0 < det2 e f)
    (hp : 0 < ρ) (hc : c = 0.4) (hc1 : c ≤ 1) (hj : ‖j‖ = 1)
    (cut : CutRay P o j D) (cm : D*⟪n+v,j⟫ ≤ 2*ρ) (cp : D*⟪p+u,j⟫ ≤ 2*ρ)
    (outside : ¬ InFan u v j) : PlanGap P o u v ρ := by
  by_contra hn
  have side1 (y : 0 ≤ det2 v j) : 0 < det2 e j := by
    by_contra! hm
    have hf : InFan v e j := (fan_iff dv).mpr ⟨y,by rw [det_flip];linarith⟩
    exact hn (a.test hp hc hc1 hj cut cm (by rw [det_flip];linarith) hf.swap)
  have side2 (x : 0 ≤ det2 j u) : 0 < det2 j f := by
    by_contra! hm
    have hf : InFan f u j := (fan_iff du).mpr ⟨by rw [det_flip];linarith,x⟩
    exact hn (b.test hp hc hc1 hj cut cp du.ne' hf).swap
  have x : 0 ≤ det2 j u := by
    by_contra! h0
    have y : 0 ≤ det2 v j := by
      by_contra! h1
      exact outside ((fan_iff hd).mpr ⟨by rw [det_flip];linarith,by rw [det_flip];linarith⟩)
    obtain ⟨r,s,hr,hs,he⟩ := a.fan
    have h2 := det_mix j u v r s
    rw [← he,dnegR,det_flip j e,det_flip j v] at h2
    linarith only [side1 y,h2,mul_nonpos_of_nonneg_of_nonpos hr h0.le,mul_nonneg hs y]
  have y : 0 ≤ det2 v j := by
    by_contra! h0
    obtain ⟨r,s,hr,hs,he⟩ := b.fan
    have h2 := det_mix j v u r s
    rw [← he,dnegR,det_flip j v] at h2
    linarith only [side2 x,h2,mul_nonpos_of_nonneg_of_nonpos hr h0.le,mul_nonneg hs x]
  have h1 := side1 y
  have h2 := side2 x
  have pv := turn_bound a.unit hj (v := v)
    (mul_neg_of_neg_of_pos (by rw [det_flip];linarith) h1)
    (by rw [det_flip j v,det_flip j e,neg_mul_neg];exact mul_nonneg y h1.le)
  have pu := turn_bound b.unit hj
    (mul_neg_of_pos_of_neg du (by rw [det_flip f j];linarith)) (mul_nonneg x h2.le)
  have fan : InFan u v (-j) := by
    rw [fan_iff hd,dnegR,dnegL,← det_flip j u,← det_flip v j]
    exact ⟨x,y⟩
  have mid := (fan_iff de).mpr ⟨h1.le,h2.le⟩
  have hc0 : 0 < c := by linarith
  exact hn ⟨j,c,hj,fan,hc,hc1,pu.trans b.far,pv.trans a.far,
    ⟨j,p,hj,InFan.left _ _,.inl rfl,b.short,b.arc a.unit hj hc0.le mid.swap,cut.projection hp cp⟩,
    j,n,hj,InFan.left _ _,.inl rfl,a.short,a.arc b.unit hj hc0.le mid,cut.projection hp cm⟩

#print axioms shield_plan
end Piercing


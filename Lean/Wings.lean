import PlanGap
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o u v e j f : Plane} {ρ c L D : ℝ}

structure Wing (u v e : Plane) (c L : ℝ) : Prop where
  unit : ‖e‖ = 1
  fan : InFan u v (-e)
  near : ⟪u,e⟫ = -c
  far : ⟪v,e⟫ ≤ 2*c-1
  transverse : det2 e v * det2 u v < 0
  cost : ‖(2*c) • e + u + v‖ ≤ L

def CutRay (P : Set Plane) (o j : Plane) (D : ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → Visible P o (o+l • j) → l ≤ D

theorem dot_frame (u v : Plane) (he : ‖e‖ = 1) :
    ⟪u,v⟫ = ⟪u,e⟫*⟪v,e⟫ + det2 e u * det2 e v := by
  have h : ⟪u,v⟫ * ⟪e,e⟫ = ⟪u,e⟫*⟪v,e⟫ + det2 e u * det2 e v := by
    simp only [det2,dot_xy];ring
  simpa only [real_inner_self_eq_norm_sq,he,one_pow,mul_one] using h

theorem turn_bound (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (a : det2 e v * det2 e j < 0) (b : 0 ≤ det2 j v * det2 j e) :
    ⟪v,j⟫ ≤ ⟪v,e⟫ := by
  have h1 := dot_frame v j he
  have h2 := dot_frame v e hj
  rw [real_inner_comm j e] at h2
  have h3 := real_inner_le_norm (-j) e
  rw [norm_neg,hj,he,inner_neg_left] at h3
  by_contra! hn
  linarith only [h1,h2,a,b,mul_nonneg (sub_nonneg.mpr hn.le)
    (show 0 ≤ 1+⟪j,e⟫ by linarith)]

theorem CutRay.bound (cut : CutRay P o j D) (hc : D*L ≤ 2*ρ) (hL : 0 ≤ L)
    {x : Plane} (hx : ⟪x,j⟫ ≤ L) :
    ∀ l : ℝ, 0 < l → Visible P o (o+l • j) → l*⟪x,j⟫ ≤ 2*ρ :=
  fun l hl hv => (mul_le_mul_of_nonneg_left hx hl.le).trans
    ((mul_le_mul_of_nonneg_right (cut l hl hv) hL).trans hc)

theorem Wing.side (h : Wing u v e c L) (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hj : ‖j‖ = 1) (cut : CutRay P o j D) (cost : D*L ≤ 2*ρ)
    (fan : InFan e v j) (hu : ‖u‖ = 1) (hc3 : 1 ≤ 3*c) : PlanGap P o u v ρ := by
  have hn : ‖(2*c) • e + u‖ ≤ 1 := by
    have a := norm_add_sq_real ((2*c) • e) u
    rw [Grid.norm_axis h.unit,hu,real_inner_smul_left,real_inner_comm u e,h.near] at a
    nlinarith only [a]
  have hne : det2 e v ≠ 0 := left_ne_zero_of_mul h.transverse.ne
  have hL := (norm_nonneg _).trans h.cost
  refine ⟨e,c,h.unit,h.fan,hc,hc1,?_,by linarith only [h.far],
    guard_direct h.unit hρ hc hc1 (by rw [h.near,neg_neg]),
    j,(2*c) • e + u,hj,fan,.inr hne,hn,?_,cut.bound cost hL ?_⟩
  · rw [h.near];linarith only [hc3]
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit,h.near];linarith
  have t := real_inner_le_norm ((2*c) • e + u + v) j
  rw [hj,mul_one] at t
  exact t.trans h.cost

theorem Wing.middle (h : Wing u v e c L) (hc : 0 < c) (hc1 : c ≤ 1)
    (hj : ‖j‖ = 1) (cut : CutRay P o j D) (cost : D*L ≤ 2*ρ)
    (hproj : ⟪v,j⟫ ≤ ⟪v,e⟫) : 1 ≤ 2*c-⟪v,j⟫ ∧ Guard P o j v ρ c := by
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

end Piercing


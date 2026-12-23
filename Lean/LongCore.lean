import Nearest
open Set
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h : ℝ} {F : Plane → Plane} {u v w x a : Plane} {i j : ι}

theorem Ref.small (ref : Ref P C R o ρ F u v i a h)
    (s : Hard P C R o ρ B F u v w j x) (hk : gapK u v < 0.13) (hb : B ≤ 2*ρ) :
    2*ρ^2 < B^2*(1-h) := by
  obtain ⟨l,y,hz,hy,ey,fy,bound⟩ := short_radius s hk hb
  have h0 := s.supported.minimum.positive
  have h1 := s.supported.minimum.radii l
  have hn : 0 < d P o (C l) := by linarith only [h0,h1,hz]
  have A := ref.min l y ⟨hz,hy,ey,fy⟩
  rw [Grid.hstar,le_div_iff₀ hn] at A
  have h2 := ref.gap
  have hp : 0 ≤ h := (show 0 ≤ gapK u v by unfold gapK;positivity).trans h2
  linarith only [mul_lt_mul_of_pos_right bound (sub_pos.mpr ref.high),
    mul_le_mul_of_nonneg_left A h0.le,mul_nonneg h0.le (mul_nonneg hp hz.le)]

theorem Ref.global (ref : Ref P C R o ρ F u v i a h)
    (s : Hard P C R o ρ B F u v w j x) : Grid.hstar P o (C j) (R j) ρ ≤ h := by
  have z := s.ref.min i (sub_pos.mp ref.member.1)
  rw [Grid.ratio_eq,Grid.ratio_eq,ref.ratio] at z
  exact le_of_mul_le_mul_left z Grid.base_pos

theorem direction (s : Hard P C R o ρ B F u v w j x) (hk : gapK u v < 0.13) :
    ∃ e, ‖e‖ = 1 ∧ InFan u v (-e) ∧ o+B • e ∈ frontier P ∧
      4*ρ < B*(1+3*max (-⟪u,e⟫) (-⟪v,e⟫)) := by
  have S := s.supported
  obtain ⟨p,hp,ep⟩ := S.clearance.attained
  have b0 := S.minimum.positive.trans S.clearance.strict
  have ne : p ≠ o := by
    intro h;rw [h,dist_self] at ep;linarith
  let e := unitDir o p
  have he : ‖e‖ = 1 := norm_unit ne
  have eq : B • e = p-o := by rw [← ep];exact dir_mul ne
  have f := nearest s hk hp ep
  rw [← eq] at f
  obtain ⟨h1,h2,h3⟩ := f
  rw [det_smul_l] at h1
  rw [det_flip,det_smul_l,det_flip e v,mul_neg,neg_neg] at h2
  have fan : InFan u v (-e) := by
    rw [fan_iff S.surrounds.1,dnegR,dnegL,← det_flip e u,← det_flip v e]
    exact ⟨nonneg_of_mul_nonneg_right h1 b0,nonneg_of_mul_nonneg_right h2 b0⟩
  refine ⟨e,he,fan,by rwa [eq,add_sub_cancel],?_⟩
  have H := S.minimum.directions S.radial
  have h4 := fan_positive (H.units _ S.first) (H.units _ S.second)
    (H.nonopp _ S.first _ S.second) fan (by intro h;simp [neg_eq_zero.mp h] at he)
  rw [inner_neg_right,inner_add_left] at h4
  rw [real_inner_smul_right,real_inner_smul_right] at h3
  have mx : max ⟪u,e⟫ ⟪v,e⟫ < max (-⟪u,e⟫) (-⟪v,e⟫) :=
    max_lt (lt_max_of_lt_right (by linarith)) (lt_max_of_lt_left (by linarith))
  rw [← mul_max_of_nonneg _ _ b0.le] at h3
  have h5 : 0 < B*max ⟪u,e⟫ ⟪v,e⟫ := by
    by_contra! h
    rw [max_eq_left h] at h3
    linarith only [s.close,h3]
  rw [max_eq_right h5.le] at h3
  linarith only [h3,mul_lt_mul_of_pos_left mx b0]

#print axioms direction
#print axioms Ref.small
end Piercing.Long

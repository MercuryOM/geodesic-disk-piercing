import Double
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a b u v e j : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {r s ρ c t l : ℝ}

theorem guard_direct (he : ‖e‖ = 1) (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : c ≤ -⟪v,e⟫) : Guard P o e v ρ c := by
  refine ⟨e,c • e,he,InFan.left _ _,Or.inl rfl,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,he,mul_one]; exact hc1
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he];simp
  intro l hl _
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  exact (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)).trans (by linarith)

theorem small_algebra {z h : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (ht : 0 < t)
    (hz : 0 < z) (hk : 1 ≤ 2*c+h) (hb : (1-h)*t ≥ z+ρ) :
    ρ/c ≤ ρ+(1+h)*t := by
  have h1 : ρ < 2*c*t := by linarith only [hb,hz,mul_le_mul_of_nonneg_right hk ht.le]
  rw [div_le_iff₀ hc]
  have he := mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hc1)
  linarith only [he,mul_le_mul_of_nonneg_left hk (mul_pos hc ht).le]

theorem Sweep.guarded (H : Sweep P o a b u v r s F f)
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hz : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hf : InFan u v e)
    (hc : 0 < c) (hc1 : c ≤ 1) (hk : 1 ≤ 2*c-⟪v,e⟫)
    (guard : Guard P o e v ρ c) (clip : Clip P o e (ρ/c) l)
    (hp : 0 < d P o a-r) : o+l • e ∈ geoDisk P a r := by
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := H.closed_crossing hd he hf
  have hq' : Passage P o q e t := ⟨hq,he,ht,hv,eq⟩
  have ep := add_sub_cancel_left o (l • e)
  rcases le_or_gt t l with h|h
  · by_contra miss
    have h1 := H.radial.project H.region H.base H.left hq H.unitU H.dirU
    have h2 := H.radial.project H.region H.base H.right hq H.unitV H.dirV
    rw [hq'.image H.radial,real_inner_smul_right] at h1 h2
    have hb : d P a q ≤ r-ρ-(-⟪v,e⟫)*t := by linarith only [heq,H.meet,h2,hs]
    have sm := small_miss H.region H.left clip.visible he eq ep ht.le h hr hb miss
    have hu := real_inner_le_norm u e
    rw [H.unitU,he,mul_one] at hu
    have hu' : (1-(-⟪v,e⟫))*t ≥ (d P o a-r)+ρ := by
      linarith only [h1,hb,mul_le_mul_of_nonneg_right hu ht.le]
    have ok := small_algebra hc hc1 ht hp (by linarith only [hk]) hu'
    linarith only [ok,sm,clip.bound]
  have hclip := (min_le_iff.mp (clip.before ht hv eq)).resolve_right h.not_ge
  have el : l = ρ/c := clip.bound.antisymm hclip
  have hl : 0 < l := el.symm ▸ div_pos hρ hc
  apply large_crossing_hit H.region H.left H.base hq hv eq ep hl h.le hr
    (show d P o a - r = d P a o - r by rw [d_symm])
  have hpos : 0 ≤ t/l-1 := sub_nonneg.mpr ((one_le_div hl).mpr h.le)
  have hh : ρ*(t/l-1) = c*t-ρ := by rw [el];field_simp
  linarith only [hh,mul_le_mul_of_nonneg_right hz hpos,H.guard hs hq' heq guard]

#print axioms Sweep.guarded
end Piercing


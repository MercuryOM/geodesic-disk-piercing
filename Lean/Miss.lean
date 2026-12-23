import LongRay
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a b u v e : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {r s ρ k l : ℝ}

structure OffAxis (P : Set Plane) (o a u e : Plane) (r ρ k l : ℝ) : Prop where
  missed : o+l • e ∉ geoDisk P a r
  crossing : ∃ t : ℝ, 0 < t ∧ t ≤ l ∧ (1+k)*t < l-ρ ∧
    d P o a-r+ρ ≤ (⟪u,e⟫-k)*t ∧
    dist (d P o a • u) (t • e) ≤ r-ρ-k*t
  angle : 2*k*ρ + k*(1+k)*(d P o a-r) < (1-k)*ρ*⟪u,e⟫

theorem miss_angle {t U z : ℝ} (hρ : 0 < ρ) (hk : 0 < k) (ht : 0 < t) (hz : 0 < z)
    (h1 : z+ρ ≤ (U-k)*t) (h2 : (1+k)*t < l-ρ) (hl : l ≤ ρ/k) :
    2*k*ρ + k*(1+k)*z < (1-k)*ρ*U := by
  have h3 : 0 < U-k := pos_of_mul_pos_left (lt_of_lt_of_le (add_pos hz hρ) h1) ht.le
  have h4 : k*(1+k)*t < (1-k)*ρ := by
    rw [le_div_iff₀ hk] at hl
    linarith only [mul_lt_mul_of_pos_left h2 hk,hl]
  linarith only [mul_lt_mul_of_pos_right h4 h3,
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ k*(1+k) by positivity)]

theorem Sweep.off_axis (H : Sweep P o a b u v r s F f)
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hz : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hf : InFan u v e)
    (hk : 0 < k) (hke : -⟪v,e⟫ = k)
    (clip : Clip P o e (ρ/k) l) (hp : 0 < d P o a-r)
    (miss : o+l • e ∉ geoDisk P a r) : OffAxis P o a u e r ρ k l := by
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := H.closed_crossing hd he hf
  have h1 := H.radial.project H.region H.base H.left hq H.unitU H.dirU
  have h2 := H.radial.project H.region H.base H.right hq H.unitV H.dirV
  have h3 := H.radial.nonexpansive H.region H.base H.left hq
  rw [H.dirU,H.radial.direct hq hv,eq] at h3
  rw [H.radial.direct hq hv,eq,real_inner_smul_right] at h1 h2
  have hb : d P a q ≤ r-ρ-k*t := by rw [← hke];linarith only [heq,H.meet,h2,hs]
  have ep := add_sub_cancel_left o (l • e)
  rcases le_or_gt t l with h|h
  · have sm := small_miss H.region H.left clip.visible he eq ep ht.le h hr hb miss
    have pr : d P o a-r+ρ ≤ (⟪u,e⟫-k)*t := by linarith only [h1,hb]
    exact ⟨miss,⟨t,ht,h,sm,pr,h3.trans hb⟩,miss_angle hρ hk ht hp pr sm clip.bound⟩
  have hclip := (min_le_iff.mp (clip.before ht hv eq)).resolve_right h.not_ge
  have el : l = ρ/k := clip.bound.antisymm hclip
  have hl : 0 < l := el.symm ▸ div_pos hρ hk
  exfalso
  apply miss
  apply large_crossing_hit H.region H.left H.base hq hv eq ep hl h.le hr
    (show d P o a - r = d P a o - r by rw [d_symm])
  have ht' := large_crossing (d P o a-r) ρ l t k hl ht.le hz
    (by rw [el,div_mul_cancel₀ _ hk.ne'];exact hz) hp.le
  linarith only [hb,ht']

#print axioms Sweep.off_axis
end Piercing

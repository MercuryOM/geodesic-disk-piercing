import Geometry3
open Set
open scoped RealInnerProductSpace
namespace Piercing

variable {P V : Set Plane} {o c b u v e : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {r s ρ : ℝ}

/-- Uniform in the ordinary ray. The lower bound respects the original scale. -/
theorem Sweep.support_arc (H : Sweep P o c b u v r s F f)
    (hρ : 0 < ρ) (hc : d P o c - r = ρ) (hb : d P o b - s = ρ) (hn : u ≠ v)
    (hv : Corners P V) :
    ρ < 2*ρ/‖u+v‖ ∧
    ∀ e : Plane, ‖e‖ = 1 → Ordinary V o e → 0 < ⟪u+v,e⟫ →
      det2 e u ≤ 0 → 0 ≤ det2 e v →
      ∀ a : ℝ, 0 ≤ a → a ≤ 2*ρ/‖u+v‖ → o + a • e ∈ P := by
  have hpos := norm_pos_iff.mpr H.not_antipodal
  have hlt : ‖u+v‖ < 2 := by
    have he := parallelogram_law_with_norm ℝ u v
    rw [H.unitU,H.unitV] at he
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
    nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  intro e he hOrd hside hl hr a ha ha'
  obtain ⟨j,_,t,ht,hvis,eq,hL,_⟩ := H.crossing hv he hOrd hside hl hr
  have hi := real_inner_le_norm (u+v) e
  rw [he,mul_one] at hi
  have hB : 2*ρ / ‖u+v‖ ≤ t := by
    rw [div_le_iff₀ hpos]
    rw [hc,hb] at hL
    exact (by linarith only [hL,mul_le_mul_of_nonneg_left hi ht.le])
  have hI : a/t ∈ timeSet := ⟨div_nonneg ha ht.le,(div_le_one ht).mpr (ha'.trans hB)⟩
  have h := hvis hI
  rwa [linePt,eq,smul_smul,div_mul_cancel₀ _ ht.ne'] at h

#print axioms Sweep.support_arc
end Piercing

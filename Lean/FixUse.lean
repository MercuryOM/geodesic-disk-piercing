import FixHit
import FixSpec
import FixBand
open Set
open scoped RealInnerProductSpace
namespace Piercing.Fix
open Grid (base base_pos)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B c t b : ℝ} {F : Plane → Plane} {u v w z x : Plane} {i j : ι} {g : Band}

theorem four (h : Hard P C R o ρ B F u v w j x)
    (shape : Cap.Shape (gapK u v) c t b) (hz : ‖z‖ = 1)
    (img : F (C i) = d P o (C i) • z) (hp : 0 < d P o (C i)-R i)
    (fits : FitsBand g (gapK u v) c t b (X (midRay u v) z) (Grid.ratio P o (C j) (R j) ρ))
    (rows : Range g g.start base)
    (gain : Gain g.short (gapK u v) ⟪z,midRay u v⟫ * d P o (C i) ≤ ρ+(d P o (C i)-R i)) :
    Pierces (fun i => geoDisk P (C i) (R i)) P 4 := by
  have s := h.supported
  have m := s.minimum
  have hm := mid_unit ((m.directions s.radial).nonopp _ s.first _ s.second)
  have he : ∃ σ : ℝ, |σ| = 1 ∧ 0 ≤ Y (midRay u v) σ z := by
    rcases le_total 0 (det2 (midRay u v) z) with a|a
    · exact ⟨1,abs_one,by rw [Y,one_mul];exact mul_nonneg base_pos.le a⟩
    exact ⟨-1,by norm_num,by rw [Y,neg_one_mul];exact mul_nonneg base_pos.le (neg_nonneg.mpr a)⟩
  obtain ⟨σ,hs,hv⟩ := he
  obtain ⟨r,vf,config,low,bound⟩ := choose_row (u := ⟪z,midRay u v⟫) fits rows (xy_norm hm hz hs) hv
  let q := M/ρ
  have hq := show 0 < q from div_pos base_pos m.positive
  have eq := show q*ρ = M from div_mul_cancel₀ _ m.positive.ne'
  have virt : Virtual C R F z (r.A/q) 0 := by
    apply m.virtual_scaled s.radial hz img rfl hp.le
    rw [div_le_div_iff₀ (add_pos m.positive hp) hq]
    linarith only [mul_le_mul_of_nonneg_left gain config.hp.le,
      mul_le_mul_of_nonneg_right bound (d_nonneg P o (C i)),
      congrArg (fun x => x*d P o (C i)) eq]
  have safe := Cap.safe_of_shape s h.failed shape
  refine ⟨fun j => Grid.place o q (site r (midRay u v) σ j),?_,?_⟩
  · intro j
    exact safe _ (site_in shape hm m.positive hs hq eq vf j)
  intro l
  obtain ⟨a,ha,ea⟩ := Grid.vector_direction s l
  exact disk m s.radial safe shape hm hs hq eq vf ha ea (make_spec h hm hs hz hq eq config low virt ha ea)

#print axioms four
end Piercing.Fix

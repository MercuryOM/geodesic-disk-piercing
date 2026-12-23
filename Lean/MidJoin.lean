import MidHit
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {l r H c t m p a ε b : ℝ}
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w x e y : Plane} {i j : ι}

theorem Row.fill (row : Row l r H)
    (S : Supported P C R o ρ B F u v w)
    (hk : 0.13 ≤ gapK u v) (hk1 : gapK u v < 1/4)
    (low : l*ρ ≤ B) (high : B ≤ r*ρ) (close : B < 4*ρ)
    (rat : ∀ i x, 0 < d P o (C i)-R i → ‖x‖ = 1 → F (C i) = d P o (C i) • x →
      InFan u v (-x) → H ≤ Grid.hstar P o (C i) (R i) ρ) :
    GapPoint P C R o F u v := by
  obtain ⟨c,t,m,p,a,ε,b,T⟩ := row
  obtain ⟨e,he,ef,hu,hv,gu,gv⟩ := T.plan S hk hk1 high close
  have g := S.minimum
  have hp := g.positive
  have h0 := div_pos hp T.pos
  have hB : ρ/c ≤ B := by
    rw [div_le_iff₀ T.pos]
    linarith only [mul_le_mul_of_nonneg_right low T.pos.le,
      mul_le_mul_of_nonneg_right T.size hp.le]
  have vis : Visible P o (o+(ρ/c) • e) := by
    apply visible_iff.mpr
    apply Subset.trans _ S.clearance.inner
    apply (convex_closedBall o B).segment_subset (mem_closedBall_self (h0.le.trans hB))
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_pos h0]
  refine ⟨_,by simpa using vis end_mem,?_⟩
  intro i x hz hx hi hf
  obtain ⟨j,hj⟩ := S.first
  obtain ⟨k,hk'⟩ := S.second
  obtain ⟨f,hf1⟩ := hj.target_sweep g S.radial hz hx hi
  obtain ⟨f',hf2⟩ := hk'.target_sweep g S.radial hz hx hi
  have r0 := rat i x hz hx hi hf
  rcases guarded_choice hj.2.1 hk'.2.1 hx S.surrounds.1 hf1.not_antipodal
    hf2.not_antipodal hf ef with h|h
  · exact T.hit S low hi hx he hz r0 vis S.first h.1 h.2 hu gu
  exact T.hit S low hi hx he hz r0 vis S.second h.1 h.2 hv gv

theorem Row.block (row : Row l r H)
    (s : Hard P C R o ρ B F u v w j y)
    (hk : 0.13 ≤ gapK u v) (hk1 : gapK u v < 1/4)
    (low : l*ρ ≤ B) (high : B ≤ r*ρ)
    (hh : H ≤ gapK u v ∨ H ≤ Grid.hstar P o (C j) (R j) ρ) : False := by
  have S := s.supported
  apply s.failed
  apply row.fill S hk hk1 low high s.close
  intro i x hz hx hi hf
  rcases hh with h|h
  · have D := S.minimum.directions S.radial
    rcases gap_projection (D.units _ S.first) (D.units _ S.second) hx rfl hf with d|d
    · exact h.trans (d.trans (ratio S S.first hz hi))
    exact h.trans (d.trans (ratio S S.second hz hi))
  have h' := s.ref.min i (sub_pos.mp hz)
  rw [Grid.ratio_eq,Grid.ratio_eq] at h'
  exact h.trans (le_of_mul_le_mul_left h' Grid.base_pos)

#print axioms Row.fill
#print axioms Row.block
end Piercing.Mid

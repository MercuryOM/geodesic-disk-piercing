import Miss
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B r : ℝ} {F : Plane → Plane} {u v w : Plane}

def MissWitness (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) (u v : Plane) :=
  ∃ (i : ι) (x : Plane) (l : ℝ), 0 < d P o (C i)-R i ∧ ‖x‖ = 1 ∧
    F (C i) = d P o (C i) • x ∧ InFan u v (-x) ∧
    Clip P o (midRay u v) (ρ/gapK u v) l ∧
    (1/7 ≤ gapK u v → l = ρ/gapK u v) ∧
    OffAxis P o (C i) x (midRay u v) (R i) ρ (gapK u v) l

theorem Supported.witness (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (hk1 : gapK u v < 1/3) :
    MissWitness P C R o ρ F u v := by
  have m := s.minimum
  have H := m.directions s.radial
  have hn := H.nonopp _ s.first _ s.second
  have hu := H.units _ s.first
  have hv := H.units _ s.second
  obtain ⟨a,b⟩ := mid_dot hu hv hn
  have hk := (gap_values hu hv s.surrounds.1 hk1).1
  have hp := div_pos m.positive hk
  obtain ⟨l,cl⟩ := clip_exists m.region m.origin (midRay u v) hp.le
  have hl : 1/7 ≤ gapK u v → l = ρ/gapK u v := fun h =>
    cl.bound.antisymm (cl.maximal _ hp.le le_rfl (s.bisector fail h hk1))
  have hm : o+l • midRay u v ∈ P := by simpa using cl.visible end_mem
  have nf : ¬ ∀ i x, 0 < d P o (C i)-R i → ‖x‖ = 1 →
      F (C i) = d P o (C i) • x → InFan u v (-x) →
      o+l • midRay u v ∈ geoDisk P (C i) (R i) :=
    fun h => fail ⟨_,hm,h⟩
  push Not at nf
  obtain ⟨i,x,hz,hx,ex,hf,miss⟩ := nf
  refine ⟨i,x,l,hz,hx,ex,hf,cl,hl,?_⟩
  obtain ⟨j,hj⟩ := s.first
  obtain ⟨k,hk'⟩ := s.second
  obtain ⟨f,hf1⟩ := hj.target_sweep m s.radial hz hx ex
  obtain ⟨g,hf2⟩ := hk'.target_sweep m s.radial hz hx ex
  have hr := m.positive.le.trans (m.radii i)
  have h0 := m.bound i
  rw [d_symm] at h0
  rcases midpoint_choice hu hv hx s.surrounds.1 hf1.not_antipodal hf2.not_antipodal hf with h'|h'
  · exact hf1.off_axis m.positive hr h0 hj.1 h'.1 (mid_unit hn) h'.2 hk a cl hz miss
  exact hf2.off_axis m.positive hr h0 hk'.1 h'.1 (mid_unit hn) h'.2 hk b cl hz miss

#print axioms Supported.witness
end Piercing

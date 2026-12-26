import Midpoint
open Set
namespace Piercing
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane}

theorem Supported.rotate (s : Supported P c R o ρ B F u v w) :
    Supported P c R o ρ B F v w u :=
  ⟨s.minimum,s.radial,s.clearance,s.second,s.third,s.first,
    s.surrounds.2.1,s.surrounds.2.2,s.surrounds.1⟩

theorem Supported.combine_gaps (s : Supported P c R o ρ B F u v w)
    (a : GapPoint P c R o F u v) (b : GapPoint P c R o F v w) (d' : GapPoint P c R o F w u) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 := by
  obtain ⟨p,hp,h1⟩ := a
  obtain ⟨q,hq,h2⟩ := b
  obtain ⟨r,hr,h3⟩ := d'
  have m := s.minimum
  refine ⟨![o,p,q,r],?_,?_⟩
  · intro i
    fin_cases i
    · exact m.origin
    · exact hp
    · exact hq
    · exact hr
  intro i
  rcases le_or_gt (d P o (c i)) (R i) with h|h
  · refine ⟨0,(disk_iff m.region (m.centers i) (m.positive.le.trans (m.radii i))).mpr
      ⟨m.origin,?_⟩⟩
    exact (d_symm P (c i) o).trans_le h
  have hz := sub_pos.mpr h
  obtain ⟨x,hx,e⟩ := m.direction s.radial hz
  rcases s.surrounds.cover (-x) with a|a|a
  · exact ⟨1,h1 i x hz hx e a⟩
  · exact ⟨2,h2 i x hz hx e a⟩
  exact ⟨3,h3 i x hz hx e a⟩

theorem Supported.three_midpoints (s : Supported P c R o ρ B F u v w)
    (a : 1/3 ≤ gapK u v) (b : 1/3 ≤ gapK v w) (e : 1/3 ≤ gapK w u) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 :=
  s.combine_gaps
    (s.minimum.midpoint s.radial s.first s.second s.surrounds.1 a)
    (s.minimum.midpoint s.radial s.second s.third s.surrounds.2.1 b)
    (s.minimum.midpoint s.radial s.third s.first s.surrounds.2.2 e)

#print axioms Supported.combine_gaps
end Piercing

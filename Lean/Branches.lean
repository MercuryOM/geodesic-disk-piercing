import Reduction4
import Midpoint
open Set
namespace Piercing
open Grid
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

/-- The large-ratio branch of section 4. -/
def InteriorOpen : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane},
    Supported P c R o ρ B F u v w → Reference P c R o ρ F j x →
    4*ρ ≤ B → 3/5 < hstar P o (c j) (R j) ρ →
    Pierces (fun i => geoDisk P (c i) (R i)) P 4

/-- It suffices to close one designated gap or supply four sites globally.
    The reversal of each support direction is encoded in GapPoint. -/
def GapOpen : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane},
    Supported P c R o ρ B F u v w → Reference P c R o ρ F j x →
    B < 4*ρ → gapK u v < 1/3 → ¬ InTable ρ B (hstar P o (c j) (R j) ρ) →
    GapPoint P c R o F u v ∨ Pierces (fun i => geoDisk P (c i) (R i)) P 4

theorem exact_iff_branches : ExactFour ↔ InteriorOpen ∧ GapOpen := by
  constructor
  · intro h
    have hs : SupportedCore := exact_iff_supported.mp h
    constructor
    · intro ι _ P c R o ρ B F u v w j x s _ _ _
      exact hs s
    intro ι _ P c R o ρ B F u v w j x s _ _ _ _
    exact Or.inr (hs s)
  rintro ⟨inside,gap⟩
  apply exact_iff_remaining.mpr
  intro ι _ P c R o ρ B F u v w j x s ref hn
  rcases le_or_gt (4*ρ) B with h|h
  · exact inside s ref h (lt_of_not_ge (fun e => hn (Or.inl ⟨h,e⟩)))
  by_contra hno
  have each {a b d : Plane} (S : Supported P c R o ρ B F a b d) :
      GapPoint P c R o F a b := by
    rcases le_or_gt (1/3) (gapK a b) with k|k
    · exact S.minimum.midpoint S.radial S.first S.second S.surrounds.1 k
    exact (gap S ref h k hn).resolve_right hno
  exact hno (s.combine_gaps (each s) (each s.rotate) (each s.rotate.rotate))

#print axioms Supported.three_midpoints
#print axioms exact_iff_branches
end Piercing


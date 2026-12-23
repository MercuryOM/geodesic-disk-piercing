import FixAngular
open Set
namespace Piercing
open Grid
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane}

/-- Quarter-to-third case of Section 5 including the fallback tables
and the clearance case. The finite family is arbitrary. -/
theorem Supported.quarter [Finite ι] (s : Supported P C R o ρ B F u v w)
    (lo : 1/4 ≤ gapK u v) :
    GapPoint P C R o F u v ∨ Pierces (fun i => geoDisk P (C i) (R i)) P 4 := by
  rcases le_or_gt (1/3) (gapK u v) with hi|hi
  · exact .inl (s.minimum.midpoint s.radial s.first s.second s.surrounds.1 hi)
  rcases le_or_gt (4*ρ) B with hb|hb
  · exact .inr (clearance_four s.minimum s.clearance hb)
  obtain ⟨j,x,h⟩ := pick_reference s
  by_cases tbl : InTable ρ B (hstar P o (C j) (R j) ρ)
  · exact .inr (table_pierces s h tbl)
  by_cases fail : GapPoint P C R o F u v
  · exact .inl fail
  have hard : Hard P C R o ρ B F u v w j x :=
    ⟨s,h,hb,hi,tbl,fail,s.obstruction fail hi,s.bad_disk fail hi⟩
  exact .inr (Fix.angular hard lo)

theorem Supported.all_quarter [Finite ι] (s : Supported P C R o ρ B F u v w)
    (a : 1/4 ≤ gapK u v) (b : 1/4 ≤ gapK v w) (c : 1/4 ≤ gapK w u) :
    Pierces (fun i => geoDisk P (C i) (R i)) P 4 := by
  by_contra hn
  exact hn (s.combine_gaps ((s.quarter a).resolve_right hn)
    ((s.rotate.quarter b).resolve_right hn) ((s.rotate.rotate.quarter c).resolve_right hn))

def BelowQuarter : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {C : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane},
    Hard P C R o ρ B F u v w j x → gapK u v < 1/4 →
    Pierces (fun i => geoDisk P (C i) (R i)) P 4

theorem exact_iff_below_quarter : ExactFour ↔ BelowQuarter := by
  rw [exact_iff_hard]
  constructor
  · intro h ι _ P C R o ρ B F u v w j x s _
    exact h s
  intro h ι _ P C R o ρ B F u v w j x s
  rcases le_or_gt (1/4) (gapK u v) with lo|lo
  · exact Fix.angular s lo
  exact h s lo

#print axioms Supported.quarter
#print axioms Supported.all_quarter
#print axioms exact_iff_below_quarter
end Piercing

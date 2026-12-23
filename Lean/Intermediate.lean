import MidJoin
open Set
namespace Piercing
open Mid
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w x : Plane} {j : ι}

theorem Hard.intermediate (s : Hard P C R o ρ B F u v w j x)
    (lo : 0.13 ≤ gapK u v) (hi : gapK u v < 1/4) : False := by
  have hp := s.supported.minimum.positive.trans s.supported.clearance.strict
  have h0 := s.tests.radius hp.le (test13 lo s.small) (by norm_num) (by linarith)
  rcases le_or_gt B (1.5*ρ) with h|h1
  · exact row0.block s lo hi h0 h (.inl lo)
  rcases le_or_gt B (1.75*ρ) with h|h2
  · exact row1.block s lo hi h1.le h (.inl lo)
  rcases le_or_gt B (2.15*ρ) with h|h3
  · exact row2.block s lo hi h2.le h (.inl lo)
  rcases le_or_gt B (2.6*ρ) with h|h4
  · exact row3.block s lo hi h3.le h (.inl lo)
  rcases le_or_gt B (2.9*ρ) with h|h5
  · exact row4.block s lo hi h4.le h (.inl lo)
  have a := s.off_table
  unfold Grid.InTable at a
  push Not at a
  rcases le_or_gt B (3*ρ) with h|h6
  · exact row5.block s lo hi h5.le h (.inr (a.2.1 h5.le).le)
  rcases le_or_gt B (3.2*ρ) with h|h7
  · exact row6.block s lo hi h6.le h (.inr (a.2.2.1 h6.le).le)
  rcases le_or_gt B (3.4*ρ) with h|h8
  · exact row7.block s lo hi h7.le h (.inr (a.2.2.2.1 h7.le).le)
  rcases le_or_gt B (3.7*ρ) with h|h9
  · exact row8.block s lo hi h8.le h (.inr (by linarith only [a.2.2.2.2.1 h8.le]))
  exact row9.block s lo hi h9.le s.close.le (.inr (a.2.2.2.2.2 h9.le).le)

theorem Supported.intermediate [Finite ι] (s : Supported P C R o ρ B F u v w)
    (lo : 0.13 ≤ gapK u v) :
    GapPoint P C R o F u v ∨ Pierces (fun i => geoDisk P (C i) (R i)) P 4 := by
  rcases le_or_gt (1/4) (gapK u v) with hi|hi
  · exact s.quarter hi
  rcases le_or_gt (4*ρ) B with hb|hb
  · exact .inr (clearance_four s.minimum s.clearance hb)
  obtain ⟨j,x,h⟩ := Grid.pick_reference s
  by_cases tbl : Grid.InTable ρ B (Grid.hstar P o (C j) (R j) ρ)
  · exact .inr (Grid.table_pierces s h tbl)
  left
  by_contra fail
  have small : gapK u v < 1/3 := by linarith
  have hard : Hard P C R o ρ B F u v w j x :=
    ⟨s,h,hb,small,tbl,fail,s.obstruction fail small,s.bad_disk fail small⟩
  exact hard.intermediate lo hi

def LongOpen : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {C : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane},
    Hard P C R o ρ B F u v w j x → gapK u v < 0.13 →
    Pierces (fun i => geoDisk P (C i) (R i)) P 4

theorem exact_iff_long : ExactFour ↔ LongOpen := by
  rw [exact_iff_below_quarter]
  constructor
  · intro h ι _ P C R o ρ B F u v w j x s hi
    exact h s (by linarith)
  intro h ι _ P C R o ρ B F u v w j x s hi
  rcases le_or_gt 0.13 (gapK u v) with hk|hk
  · exact (s.intermediate hk hi).elim
  exact h s hk

#print axioms Hard.intermediate
#print axioms Supported.intermediate
#print axioms exact_iff_long
end Piercing


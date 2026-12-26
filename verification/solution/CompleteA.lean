import ApplyA
import BookA0
import BookA1
import BookA2
import BookA3
open Set
namespace Piercing.Simplified

theorem validA0 : ARow bookA0 := by
  refine ⟨edgesA0,raysA0,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [bookA0,rowA0,Fin.forall_fin_succ]

theorem validA1 : ARow bookA1 := by
  refine ⟨edgesA1,raysA1,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [bookA1,rowA1,Fin.forall_fin_succ]

theorem validA2 : ARow bookA2 := by
  refine ⟨edgesA2,raysA2,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [bookA2,rowA2,Fin.forall_fin_succ]

theorem validA3 : ARow bookA3 := by
  refine ⟨edgesA3,raysA3,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [bookA3,rowA3,Fin.forall_fin_succ]

theorem complete_A {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
    {o u v w : Plane} {ρ B h : ℝ} {F : Plane → Plane}
    (s : Supported P c r o ρ B F u v w) (hm : GlobMin P c r o ρ h) (hn : 0 ≤ h)
    (branch : (4*ρ ≤ B ∧ h ≤ 0.60) ∨ (3.2*ρ ≤ B ∧ B < 4*ρ ∧ h ≤ 1/4)) :
    HasPlan P c r o ρ F := by
  rcases branch with ⟨b,hh⟩|⟨b,_,hh⟩
  · rcases le_or_gt h 0.4 with l|l
    · apply apply_A s hm validA1 <;> norm_num [bookA1,rowA1] <;> linarith
    rcases le_or_gt h 0.5 with m|m
    · apply apply_A s hm validA2 <;> norm_num [bookA2,rowA2] <;> linarith
    apply apply_A s hm validA3 <;> norm_num [bookA3,rowA3] <;> linarith
  apply apply_A s hm validA0 <;> norm_num [bookA0,rowA0] <;> linarith

#print axioms complete_A
end Piercing.Simplified

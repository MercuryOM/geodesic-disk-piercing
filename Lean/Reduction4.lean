import Combine
namespace Piercing
open Grid

/-- The reference is a minimizer over disks of positive excess.
The open branches exclude the two tables, with exact rational endpoints. -/
def Remaining : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {U V W : Plane} {j : ι} {v : Plane},
    Supported P c R o ρ B F U V W → Reference P c R o ρ F j v →
    ¬ InTable ρ B (hstar P o (c j) (R j) ρ) →
    Pierces (fun i => geoDisk P (c i) (R i)) P 4

theorem exact_iff_remaining : ExactFour ↔ Remaining := by
  rw [exact_iff_supported]
  constructor
  · intro h ι _ P c R o ρ B F U V W j v s _ _
    exact h s
  · intro h ι _ P c R o ρ B F U V W s
    obtain ⟨j,v,ref⟩ := pick_reference s
    by_cases ht : InTable ρ B (hstar P o (c j) (R j) ρ)
    · exact table_pierces s ref ht
    exact h s ref ht

/-- The clearance branch of section 3 including the endpoint h* = 3/5. -/
theorem interior_small {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {U V W : Plane} {j : ι} {v : Plane}
    (s : Supported P c R o ρ B F U V W) (ref : Reference P c R o ρ F j v)
    (hB : 4*ρ ≤ B) (h : hstar P o (c j) (R j) ρ ≤ 3/5) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 :=
  table_pierces s ref (Or.inl ⟨hB,h⟩)

#print axioms exact_iff_remaining
#print axioms interior_small
#print axioms Grid.table_pierces
#print axioms Supported.radius3
#print axioms Virtual.radius4
#print axioms Minimum.three
#print axioms Minimum.clearance
end Piercing

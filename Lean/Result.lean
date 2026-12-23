import Square
import Tree
import Compact
namespace Piercing

theorem no_three : ¬ Pierces family square 3 := by
  rintro ⟨f,_,h⟩
  apply no_three_plane (f 0) (f 1) (f 2)
  intro i
  obtain ⟨j,hj⟩ := h i
  replace hj := (family_iff i _).mp hj
  fin_cases j
  · exact Or.inl hj
  · exact Or.inr (Or.inl hj)
  · exact Or.inr (Or.inr hj)

theorem pierces_mono {ι : Type*} {P : Set Plane} {D : ι → Set Plane}
    {n m : ℕ} (hp : P.Nonempty) (hn : n ≤ m) (h : Pierces D P n) : Pierces D P m := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨f,hf,h⟩ := h
  refine ⟨fun j => if hj : j.val < n then f ⟨j.val,hj⟩ else p, ?_, ?_⟩
  · intro j
    dsimp
    split
    · apply hf
    · exact hp
  · intro i
    obtain ⟨j,hj⟩ := h i
    exact ⟨j.castLE hn, by simpa [j.isLt] using hj⟩

/-- The explicit square with its intrinsic length metric has a family of
    sixteen pairwise intersecting closed disks of piercing number exactly four. -/
theorem lower16 :
    (∀ i, (disks i).center ∈ square ∧ 0 < ((disks i).r : ℝ)) ∧
    meetAll family ∧ ∀ n, Pierces family square n ↔ 4 ≤ n := by
  refine ⟨fun i => ⟨center_mem i,pos_r i⟩,meet_pair,fun n => ?_⟩
  have hp : square.Nonempty := ⟨_,center_mem 0⟩
  constructor
  · intro h
    by_contra hn
    exact no_three (pierces_mono hp (by omega) h)
  · exact fun hn => pierces_mono hp hn four

#print axioms lower16
#print axioms no_three
#print axioms length_visible
#print axioms compact_piercing
#print axioms zero_radius
end Piercing

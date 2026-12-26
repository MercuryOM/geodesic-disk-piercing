import Domain
open Set
namespace Piercing

/-- Any finite test includes the empty test. The sites must remain in P. -/
theorem compact_piercing {ι : Type*} {P : Set Plane} (hP : IsCompact P)
    (D : ι → Set Plane) (hD : ∀ i, IsClosed (D i)) (n : ℕ)
    (hf : ∀ s : Finset ι, Pierces (fun i : ↥s => D i) P n) :
    Pierces D P n := by
  let K := {f : Fin n → Plane | ∀ j, f j ∈ P}
  have hK : IsCompact K := by
    have e : K = Set.univ.pi (fun _ : Fin n => P) := by ext f; simp [K, Set.mem_pi]
    rw [e]
    exact isCompact_univ_pi (fun _ : Fin n => hP)
  let A (i : ι) := {f : Fin n → Plane | ∃ j, f j ∈ D i}
  have ha : ∀ i, IsClosed (A i) := by
    intro i
    have e : A i = ⋃ j : Fin n, (fun f : Fin n → Plane => f j) ⁻¹' D i := by
      ext f
      simp [A]
    rw [e]
    exact isClosed_iUnion_of_finite fun j => (hD i).preimage (continuous_apply j)
  by_contra hn
  have dis : Disjoint K (⋂ i, A i) := by
    exact Set.disjoint_left.mpr fun f h g => hn ⟨f,h,mem_iInter.mp g⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subfamily_closed A ha dis
  obtain ⟨f,hf',h⟩ := hf s
  exact Set.disjoint_left.mp hs hf' (mem_iInter₂.mpr fun i hi => h ⟨i,hi⟩)

theorem zero_radius {ι : Type*} {P : Set Plane} (D : ι → Set Plane) (hm : meetAll D)
    (i : ι) (c : Plane) (hi : D i = geoDisk P c 0) : ∀ j, c ∈ D j := by
  intro j
  obtain ⟨p,hp,hj⟩ := hm i j
  rw [hi] at hp
  have hd := (length_lower P c p).trans hp.2
  have e : c = p := by simpa using hd
  exact e.symm ▸ hj

#print axioms compact_piercing
#print axioms zero_radius
end Piercing


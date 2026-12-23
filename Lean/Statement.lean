import Exact
open Set
open scoped ENNReal
namespace Piercing

/-- The disk family may be indexed by a type of any universe. Repetitions
    and singletons are allowed and only distinct pairs need be tested. -/
theorem any_family {ι : Type*} (P : Set Plane) (polygon : SimpleRegion P)
    (c : ι → Plane) (r : ι → ℝ)
    (centers : ∀ i, c i ∈ P) (radii : ∀ i, 0 ≤ r i)
    (pairs : ∀ i j, i ≠ j → ∃ p ∈ P, lengthDist P (c i) p ≤ ENNReal.ofReal (r i) ∧
      lengthDist P (c j) p ≤ ENNReal.ofReal (r j)) :
    ∃ p : Fin 4 → P, ∀ i, ∃ k, lengthDist P (c i) (p k) ≤ ENNReal.ofReal (r i) := by
  let T := Set.range (fun i => (c i,r i))
  have centers' (a : T) : a.val.1 ∈ P := by
    obtain ⟨⟨x,y⟩,i,e⟩ := a
    cases e;exact centers i
  have radii' (a : T) : 0 ≤ a.val.2 := by
    obtain ⟨⟨x,y⟩,i,e⟩ := a
    cases e;exact radii i
  have pairwise : meetAll (fun a : T => geoDisk P a.val.1 a.val.2) := by
    rintro ⟨⟨_,_⟩,i,ei⟩ ⟨⟨_,_⟩,j,ej⟩
    cases ei;cases ej
    by_cases e : i = j
    · subst j
      have h : c i ∈ geoDisk P (c i) (r i) :=
        ⟨centers i,by rw [length_self (centers i)];exact bot_le⟩
      exact ⟨_,h,h⟩
    obtain ⟨p,h,l,u⟩ := pairs i j e
    exact ⟨p,⟨h,l⟩,h,u⟩
  obtain ⟨p,h,q⟩ := upper_four P polygon T (fun a => a.val.1) (fun a => a.val.2)
    centers' radii' pairwise
  refine ⟨fun k => ⟨p k,h k⟩,?_⟩
  intro i
  obtain ⟨k,w⟩ := q ⟨(c i,r i),i,rfl⟩
  exact ⟨k,w.2⟩

/-- An expanded upper bound with explicit polygon and curve-length conditions. -/
theorem polygon_four {ι : Type*} {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin 2)))
    (compact : IsCompact P) (nonempty : (interior P).Nonempty)
    (filled : closure (interior P) = P) (hn : 3 ≤ n)
    (g : Polygon (EuclideanSpace ℝ (Fin 2)) n) (boundary : frontier P = g.boundary ℝ)
    (simple : ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
      g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u)
    (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ)
    (centers : ∀ i, c i ∈ P) (radii : ∀ i, 0 ≤ r i) :
    let δ := fun x y : EuclideanSpace ℝ (Fin 2) =>
      ⨅ γ : ℝ → EuclideanSpace ℝ (Fin 2), ⨅ _ : ContinuousOn γ (Icc 0 1) ∧
        MapsTo γ (Icc 0 1) P ∧ γ 0 = x ∧ γ 1 = y, eVariationOn γ (Icc 0 1)
    (∀ i j, i ≠ j → ∃ p ∈ P, δ (c i) p ≤ ENNReal.ofReal (r i) ∧
      δ (c j) p ≤ ENNReal.ofReal (r j)) →
    ∃ p : Fin 4 → P, ∀ i, ∃ k, δ (c i) (p k) ≤ ENNReal.ofReal (r i) :=
  any_family P ⟨compact,nonempty,filled,n,hn,g,boundary,simple⟩ c r centers radii

theorem square_witness :
    SimpleRegion square ∧
    (∀ i : Fin 16, (disks i).center ∈ square ∧ 0 < ((disks i).r : ℝ)) ∧
    (∀ i j : Fin 16, ∃ p ∈ square,
      lengthDist square (disks i).center p ≤ ENNReal.ofReal (disks i).r ∧
      lengthDist square (disks j).center p ≤ ENNReal.ofReal (disks j).r) ∧
    (∀ p : Fin 3 → square, ∃ i : Fin 16, ∀ k,
      ENNReal.ofReal (disks i).r < lengthDist square (disks i).center (p k)) := by
  refine ⟨square_simple,lower16.1,?_,?_⟩
  · intro i j
    obtain ⟨p,h,q⟩ := lower16.2.1 i j
    exact ⟨p,h.1,h.2,q.2⟩
  intro p
  by_contra! h
  apply no_three
  refine ⟨fun k => p k,fun k => (p k).property,?_⟩
  intro i
  obtain ⟨k,hk⟩ := h i
  exact ⟨k,(p k).property,hk⟩

#print axioms any_family
#print axioms polygon_four
#print axioms square_witness
end Piercing

import Result
import LowerPolygon
open Set
open scoped ENNReal
namespace Piercing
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

#print axioms square_witness
end Piercing

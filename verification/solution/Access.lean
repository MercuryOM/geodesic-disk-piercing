import Polygon
import MetricLaws
open Set
open scoped ENNReal
namespace Piercing

def Visible (P : Set Plane) (x y : Plane) := MapsTo (linePt x y) timeSet P

theorem Visible.finite {P : Set Plane} {x y : Plane} (v : Visible P x y) :
    lengthDist P x y ≠ ∞ := by rw [length_visible v]; exact edist_ne_top _ _

theorem line_nested (x y : Plane) (u t : ℝ) :
    linePt x (linePt x y t) u = linePt x y (u*t) := by
  simp [linePt,smul_smul]

theorem first_border {P : Set Plane} (hp : IsClosed P) {x y : Plane}
    (hx : x ∈ P) (hy : y ∉ interior P) :
    ∃ t ∈ timeSet, linePt x y t ∈ frontier P ∧ Visible P x (linePt x y t) ∧
      ∀ s ∈ Ico 0 t, linePt x y s ∈ interior P := by
  let A := timeSet ∩ (linePt x y ⁻¹' (interior P)ᶜ)
  have hc : Continuous (linePt x y) := by unfold linePt; fun_prop
  have ha : IsCompact A := isCompact_Icc.inter_right (isOpen_interior.isClosed_compl.preimage hc)
  obtain ⟨t,⟨ht,he⟩,hm⟩ := ha.exists_isLeast ⟨1,end_mem,by simpa using hy⟩
  have hi : ∀ s ∈ Ico 0 t, linePt x y s ∈ interior P := by
    rintro s ⟨hs,hst⟩
    by_contra hn
    exact (not_le.mpr hst) (hm ⟨⟨hs,hst.le.trans ht.2⟩,hn⟩)
  have hl : Icc 0 t ⊆ linePt x y ⁻¹' P := by
    rcases ht.1.eq_or_lt with h|h
    · subst t
      simpa using hx
    rw [← closure_Ico h.ne]
    exact closure_minimal (fun s hs => (interior_subset (hi s hs) : linePt x y s ∈ P)) (hp.preimage hc)
  refine ⟨t,ht,⟨subset_closure (hl ⟨ht.1,le_rfl⟩),he⟩,?_,hi⟩
  intro u hu
  rw [line_nested]
  exact hl ⟨mul_nonneg hu.1 ht.1,mul_le_of_le_one_left ht.1 hu.2⟩

theorem join_finite {P : Set Plane} {x y z : Plane}
    (a : lengthDist P x y ≠ ∞) (b : lengthDist P y z ≠ ∞) : lengthDist P x z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a,b⟩) (length_triangle P x y z)

private theorem via_edges {P : Set Plane} (hp : IsClosed P) {n : ℕ}
    (g : Polygon Plane (n+1)) (e : frontier P = g.boundary ℝ) :
    ∀ x ∈ P, lengthDist P (g 0) x ≠ ∞ := by
  have edge (i : Fin (n+1)) (t : ℝ) (ht : t ∈ timeSet) :
      linePt (g i) (g (finRotate _ i)) t ∈ frontier P := by
    rw [e,Polygon.boundary]
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    refine ⟨t,ht,?_⟩
    rw [Polygon.edgePath,AffineMap.lineMap_apply_module',add_comm]
    rfl
  have edgeSub (i : Fin (n+1)) (t : ℝ) (ht : t ∈ timeSet) :
      Visible P (g i) (linePt (g i) (g (finRotate _ i)) t) := by
    intro u hu
    rw [line_nested]
    exact frontier_subset_iff_isClosed.mpr hp (edge i _
      ⟨mul_nonneg hu.1 ht.1,(mul_le_of_le_one_left ht.1 hu.2).trans ht.2⟩)
  have start : g 0 ∈ frontier P := by simpa using edge 0 0 start_mem
  have vertices (i : Fin (n+1)) : lengthDist P (g 0) (g i) ≠ ∞ := by
    obtain ⟨k,hk⟩ := i
    induction k with
    | zero => exact (length_self (frontier_subset_iff_isClosed.mpr hp start)).trans_ne ENNReal.zero_ne_top
    | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_lt_succ hk
      have hh := (edgeSub ⟨k,by omega⟩ 1 end_mem).finite
      rw [line_one,finRotate_of_lt hkn] at hh
      exact join_finite (ih (by omega)) hh
  intro x hx
  obtain ⟨t,_,hb,hv,_⟩ := first_border hp hx start.2
  rw [e,Polygon.boundary] at hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  rw [Polygon.edgeSet_eq_image_edgePath] at hi
  obtain ⟨s,hs,es⟩ := hi
  have h := (edgeSub i s hs).finite
  rw [Polygon.edgePath,AffineMap.lineMap_apply_module',add_comm] at es
  change linePt _ _ _ = _ at es
  rw [es] at h
  exact join_finite (join_finite (vertices i) h) ((length_symm _ _ _).trans_ne hv.finite)

theorem finite_length {P : Set Plane} (hp : SimpleRegion P)
    {x y : Plane} (hx : x ∈ P) (hy : y ∈ P) : lengthDist P x y ≠ ∞ := by
  obtain ⟨hc,_,_,n,hn,g,e,_⟩ := hp
  cases n with
  | zero => omega
  | succ n =>
    have via := via_edges hc.isClosed g e
    exact join_finite ((length_symm _ _ _).trans_ne (via x hx)) (via y hy)

#print axioms first_border
#print axioms finite_length
end Piercing



import Problem
import Network
open Set Piercing
open scoped ENNReal
namespace DCG
variable {P : Set E} {x y : E}

theorem region_iff : Region P ↔ SimpleRegion P := by
  constructor
  · rintro ⟨cl,bd,ne,h,n,hn,v,hfront,inj⟩
    refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨cl,bd⟩,ne,
      Subset.antisymm (closure_minimal interior_subset cl) h,n,hn,⟨v⟩,?_,?_⟩
    · ext z
      rw [hfront, Polygon.boundary, mem_iUnion]
      simp only [Polygon.edgeSet, affineSegment_eq_segment]
    · intro i j t u ht hu e
      have eq := inj (a₁ := (i, ⟨t,ht⟩)) (a₂ := (j, ⟨u,hu⟩)) e
      exact ⟨congrArg Prod.fst eq,congrArg (fun a => a.2.val) eq⟩
  · rintro ⟨cp,ne,h,n,hn,g,hfront,inj⟩
    refine ⟨cp.isClosed,cp.isBounded,ne,h.ge,n,hn,g.vertices,?_,?_⟩
    · intro z
      rw [hfront, Polygon.boundary, mem_iUnion]
      simp only [Polygon.edgeSet, affineSegment_eq_segment]

    · rintro ⟨i,t,ht⟩ ⟨j,u,hu⟩ e
      obtain ⟨a,b⟩ := inj i j t u ht hu e
      subst j u
      rfl

theorem walk_bound (hp : SimpleRegion P) {s : ℝ} (w : Walk P x y s) :
    x ∈ P ∧ y ∈ P ∧ d P x y ≤ s := by
  induction w with
  | stop z hz => exact ⟨hz,hz,(d_self hz).le⟩
  | @edge u v z t h _ ih =>
    have hu := h (left_mem_segment ℝ u v)
    have hv := visible_iff.mpr h
    refine ⟨hu,ih.2.1,(d_triangle hp hu ih.1 ih.2.1).trans ?_⟩
    rw [hv.eq_dist]
    exact add_le_add_right ih.2.2 _

theorem shortest (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) :
    Walk P x y (d P x y) := by
  obtain ⟨S,sub,N⟩ := network_exists hp (Set.finite_singleton y |>.insert x)
    (insert_subset hx (singleton_subset_iff.mpr hy))
  have h1 : x ∈ S := sub (by simp)
  have h2 : y ∈ S := sub (by simp)
  by_contra h
  let T := {u ∈ S | ¬ Walk P u y (d P u y)}
  have fs : T.Finite := N.finite.subset (fun _ a => a.1)
  obtain ⟨u,⟨hu,bad⟩,hm⟩ := fs.exists_minimalFor (fun u => d P u y) T ⟨x,h1,h⟩
  have ne : u ≠ y := by
    rintro rfl
    rw [d_self hy] at bad
    exact bad (.stop _ hy)
  obtain ⟨v,hv,step⟩ := N.next u hu y h2 ne
  have lt : d P v y < d P u y := by
    rw [← step.eq]
    exact lt_add_of_pos_left _ (N.pos hu hv step.ne.symm)
  have w : Walk P v y (d P v y) := by
    by_contra bad'
    exact lt.not_ge (hm ⟨hv,bad'⟩ lt.le)
  apply bad
  rw [← step.eq,step.vis.eq_dist]
  exact Walk.edge (visible_iff.mp step.vis) w

theorem ball_eq (hp : SimpleRegion P) (hx : x ∈ P) {r : ℝ} (hr : 0 ≤ r) :
    Ball P x r = geoDisk P x r := by
  ext z
  rw [disk_iff hp hx hr]
  constructor
  · rintro ⟨s,w,b⟩
    obtain ⟨_,hz,l⟩ := walk_bound hp w
    exact ⟨hz,l.trans b⟩
  · rintro ⟨hz,l⟩
    exact ⟨_,shortest hp hx hz,l⟩
#print axioms region_iff
#print axioms shortest
#print axioms ball_eq
end DCG


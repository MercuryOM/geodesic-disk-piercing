import Geodesic
open Set Filter
open scoped Topology
namespace Piercing

variable {P : Set Plane} {x y : Plane}

theorem visible_iff : Visible P x y ↔ segment ℝ x y ⊆ P := by
  rw [segment_eq_image_lineMap,image_subset_iff]
  have e : ⇑(AffineMap.lineMap x y : ℝ →ᵃ[ℝ] Plane) = linePt x y := by
    funext t
    rw [AffineMap.lineMap_apply_module',add_comm]
    rfl
  rw [e]
  rfl

theorem line_between (x y : Plane) {t : ℝ} (ht : t ∈ timeSet) :
    Wbtw ℝ x (linePt x y t) y := by
  refine ⟨t,ht,?_⟩
  rw [AffineMap.lineMap_apply_module',add_comm]
  rfl

/-- Exclude every closed polygon edge that does not contain the base point. -/
theorem nearby_border (hp : SimpleRegion P) (x : Plane) :
    ∃ ε > 0, ∀ w ∈ Metric.ball x ε, w ∈ frontier P → segment ℝ w x ⊆ P := by
  obtain ⟨hc,_,_,n,_,g,he,_⟩ := hp
  have ev : ∀ᶠ w in 𝓝 x, ∀ i, w ∈ g.edgeSet ℝ i → x ∈ g.edgeSet ℝ i := by
    rw [eventually_all]
    intro i
    by_cases hi : x ∈ g.edgeSet ℝ i
    · exact Eventually.of_forall fun _ _ => hi
    have hcl : IsClosed (g.edgeSet ℝ i) := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      apply IsCompact.isClosed
      apply isCompact_Icc.image
      simp only [Polygon.edgePath]
      fun_prop
    filter_upwards [hcl.isOpen_compl.mem_nhds hi] with w hw hw'
    exact (hw hw').elim
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨ε,hε,?_⟩
  intro w hw hb
  rw [he,Polygon.boundary] at hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  have cv : Convex ℝ (g.edgeSet ℝ i) := by
    rw [Polygon.edgeSet,affineSegment_eq_segment]
    exact convex_segment _ _
  refine (cv.segment_subset hi (hh hw i hi)).trans ?_
  intro z hz
  apply frontier_subset_iff_isClosed.mpr hc.isClosed
  rw [he,Polygon.boundary]
  exact mem_iUnion.mpr ⟨i,hz⟩

theorem locally_visible (hp : SimpleRegion P) (x : Plane) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, y ∈ P → Visible P x y := by
  obtain ⟨ε,hε,h⟩ := nearby_border hp x
  refine ⟨ε,hε,?_⟩
  intro y hy hyP
  rw [visible_iff,segment_symm]
  intro z hz
  by_contra hn
  obtain ⟨t,ht,hw,_,_⟩ := first_border hp.1.isClosed hyP
    (show z ∉ interior P from fun e => hn (interior_subset e))
  have hb := (convex_ball x ε).segment_subset hy (Metric.mem_ball_self hε) hz
  have hw' := (convex_ball x ε).segment_subset hy hb (line_between y z ht).mem_segment
  exact hn (h _ hw' hw ((mem_segment_iff_wbtw.mp hz).trans_left_right
    (line_between y z ht)).mem_segment)

theorem continuous_distance (hp : SimpleRegion P) (hx : x ∈ P) :
    ContinuousOn (d P x) P := by
  intro y hy
  obtain ⟨ε,hε,he⟩ := locally_visible hp y
  rw [Metric.continuousWithinAt_iff]
  intro δ hδ
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro z hz h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  have e := (he z h1 hz).eq_dist
  have u := d_triangle hp hx hy hz
  have v := d_triangle hp hx hz hy
  rw [d_symm P z y] at v
  rw [dist_comm] at h2
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

#print axioms locally_visible
#print axioms continuous_distance
end Piercing


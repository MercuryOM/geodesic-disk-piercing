import Local
open Set Filter
open scoped Topology
namespace Piercing

variable {P : Set Plane} {n : ℕ} {g : Polygon Plane n}

def Corners (P V : Set Plane) : Prop :=
  V.Finite ∧ V ⊆ frontier P ∧
    ∀ x ∉ V, ∃ ε > 0, ∀ y ∈ P ∩ Metric.ball x ε, ∀ z ∈ P ∩ Metric.ball x ε, Visible P y z

private theorem edge_parameters {x : Plane} (hx : x ∉ Set.range g.vertices)
    {i : Fin n} (hi : x ∈ g.edgeSet ℝ i) :
    ∃ t ∈ Ico (0:ℝ) 1, g.edgePath ℝ i t = x := by
  rw [Polygon.edgeSet_eq_image_edgePath] at hi
  obtain ⟨t,⟨ht,hu⟩,e⟩ := hi
  refine ⟨t,⟨ht,hu.lt_of_ne ?_⟩,e⟩
  intro he
  subst t
  exact hx ⟨finRotate n i,by simpa [Polygon.edgePath] using e⟩

private theorem convex_border_patch (hp : IsClosed P) (hb : frontier P = g.boundary ℝ)
    (hs : ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
      g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u)
    {x : Plane} (hx : x ∉ Set.range g.vertices) :
    ∃ ε > 0, ∀ y ∈ frontier P ∩ Metric.ball x ε, ∀ z ∈ frontier P ∩ Metric.ball x ε,
      segment ℝ y z ⊆ P := by
  have ev : ∀ᶠ w in 𝓝 x, ∀ i, w ∈ g.edgeSet ℝ i → x ∈ g.edgeSet ℝ i := by
    rw [eventually_all]
    intro i
    by_cases hi : x ∈ g.edgeSet ℝ i
    · exact Eventually.of_forall fun _ _ => hi
    have hcl : IsClosed (g.edgeSet ℝ i) := by
      rw [Polygon.edgeSet_eq_image_edgePath]
      exact (isCompact_Icc.image (by simp only [Polygon.edgePath]; fun_prop)).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds hi] with w hw hw'
    exact (hw hw').elim
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp ev
  refine ⟨ε,hε,?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  rw [hb,Polygon.boundary] at hy hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  obtain ⟨a,ha,ea⟩ := edge_parameters hx (hh hy' i hi)
  obtain ⟨b,hb',eb⟩ := edge_parameters hx (hh hz' j hj)
  have hij := (hs i j a b ha hb' (ea.trans eb.symm)).1
  subst j
  have cv : Convex ℝ (g.edgeSet ℝ i) := by
    rw [Polygon.edgeSet,affineSegment_eq_segment]
    exact convex_segment _ _
  intro w hw
  apply frontier_subset_iff_isClosed.mpr hp
  rw [hb,Polygon.boundary]
  exact mem_iUnion.mpr ⟨i,cv.segment_subset hi hj hw⟩

/-- A missing point of a chord has frontier crossings on both sides. -/
theorem corners_exist (hp : SimpleRegion P) : ∃ V, Corners P V := by
  obtain ⟨hc,_,_,n,_,g,e,hs⟩ := hp
  refine ⟨Set.range g.vertices,finite_range _,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [e,Polygon.boundary]
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨0,start_mem,by simp [Polygon.edgePath]⟩
  intro x hx
  obtain ⟨ε,hε,h⟩ := convex_border_patch hc.isClosed e hs hx
  refine ⟨ε,hε,?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  rw [visible_iff]
  intro w hw
  by_contra hn
  have hwi : w ∉ interior P := fun h' => hn (interior_subset h')
  obtain ⟨t,ht,ht',_⟩ := first_border hc.isClosed hy hwi
  obtain ⟨u,hu,hu',_⟩ := first_border hc.isClosed hz hwi
  have cv := convex_ball x ε
  have hw' := cv.segment_subset hy' hz' hw
  have a := line_between y w ht
  have b := line_between z w hu
  have l := cv.segment_subset hy' hw' a.mem_segment
  have r := cv.segment_subset hz' hw' b.mem_segment
  have bt := (mem_segment_iff_wbtw.mp hw).trans_left_right a
  exact hn (h _ ⟨ht',l⟩ _ ⟨hu',r⟩ (bt.symm.trans_left_right b).symm.mem_segment)

#print axioms corners_exist
end Piercing

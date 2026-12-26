import BorderCycle
open Set Filter
open scoped Topology
namespace Piercing
variable {P B C : Set Plane}

theorem border_flat_somewhere (hp : SimpleRegion P) :
    ∃ p ∈ frontier P, ∃ r > 0, ∃ L : Plane →ₗ[ℝ] ℝ, (∃ v, 0 < L v) ∧ FlatAt P p r L := by
  obtain ⟨_,_,_,n,hn,g,he,h⟩ := hp
  have hs : SimpleEdges g := h
  let i : Fin n := ⟨0,by omega⟩
  let p := edge g i (1/2)
  let L := axis (g (finRotate n i) - g i)
  have hp' : p ∈ frontier P := by
    rw [he,Polygon.boundary]
    apply mem_iUnion.mpr
    refine ⟨i,?_⟩
    rw [Polygon.edgeSet_eq_image_edgePath]
    exact ⟨1/2,by norm_num,rfl⟩
  have hl : L p = L (g i) := axis_segment (edge_segment (by constructor <;> norm_num))
  have hnear : ∀ᶠ w in 𝓝 p, w ∈ g.boundary ℝ → L w = L p := by
    apply edge_near
    intro j t ht et
    rcases hs.at_start (i := i) (t := 1/2) (by norm_num) j t ht et with ⟨hj,_⟩|⟨_,_,h0⟩
    · subst j
      filter_upwards [eventually_mem_nhdsWithin] with u hu
      exact (axis_segment (edge_segment hu)).trans hl.symm
    · norm_num at h0
  obtain ⟨r,hr,h'⟩ := Metric.mem_nhds_iff.mp hnear
  exact ⟨p,hp',r,hr,L,axis_pos (hs.ne i),fun _ hz hw => h' hz (he ▸ hw)⟩

private theorem exterior_piece (hB : IsOpen B) (hC : IsOpen C)
    (hc : Pᶜ = B ∪ C) (hd : Disjoint B C) : OutsidePart P B := by
  have hb : B ⊆ Pᶜ := hc.symm ▸ subset_union_left
  refine ⟨hB,Set.disjoint_left.mpr (fun _ a b => hb b a),?_⟩
  intro p h
  have hn : p ∉ interior P := by
    intro h'
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp h.1 _ isOpen_interior h'
    exact hb hw' (interior_subset hw)
  refine ⟨subset_closure ?_,hn⟩
  by_contra hnot
  have e : p ∈ Pᶜ := hnot
  rw [hc] at e
  rcases e with e|e
  · exact h.2 (hB.interior_eq.symm ▸ e)
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp h.1 _ hC e
  exact Set.disjoint_left.mp hd hw' hw

/-- No Jordan or exterior connectivity assumption is needed. -/
theorem exterior_connected (hp : SimpleRegion P) : IsPreconnected Pᶜ := by
  intro u v hu hv hcov h1 h2
  by_contra hn
  let U := Pᶜ ∩ u
  let W := Pᶜ ∩ v
  have hU : IsOpen U := hp.1.isClosed.isOpen_compl.inter hu
  have hW : IsOpen W := hp.1.isClosed.isOpen_compl.inter hv
  have hD : Disjoint U W := Set.disjoint_left.mpr fun x a b => hn ⟨x,a.1,a.2,b.2⟩
  have eq : Pᶜ = U ∪ W := by
    unfold U W
    rw [← inter_union_distrib_left,inter_eq_self_of_subset_left hcov]
  have a := exterior_piece hU hW eq hD
  have b := exterior_piece hW hU (eq.trans (union_comm _ _)) hD.symm
  obtain ⟨p,hp',r,hr,L,hL,hf⟩ := border_flat_somewhere hp
  have pU : p ∈ frontier U := by rwa [a.full_boundary hp h1]
  have pW : p ∈ frontier W := by rwa [b.full_boundary hp h2]
  have hI : p ∈ closure (interior P) := by rw [hp.2.2.1]; exact hp.1.isClosed.frontier_subset hp'
  exact no_three_sides hU hW isOpen_interior hD (a.outside.symm.mono_right interior_subset)
    (b.outside.symm.mono_right interior_subset) pU.1 pW.1 hI hr L hL
    (fun _ h e => hf _ h (a.border e)) (fun _ h e => hf _ h (b.border e))
    (fun _ h e => hf _ h (frontier_interior_subset e))

#print axioms exterior_connected
end Piercing


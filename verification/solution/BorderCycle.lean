import BorderTools
import Mathlib.Data.ZMod.Defs
open Set Filter
open scoped Topology
namespace Piercing
variable {B P : Set Plane} {n : ℕ} {g : Polygon Plane n}

theorem edge_segment {i : Fin n} {u : ℝ} (hu : u ∈ timeSet) :
    edge g i u ∈ segment ℝ (g i) (g (finRotate n i)) :=
  mem_segment_iff_wbtw.mpr ⟨u,hu,rfl⟩

theorem edge_initial {i : Fin n} {u t : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (h : u ≤ t) :
    edge g i u ∈ segment ℝ (edge g i t) (g i) := by
  rw [segment_symm]
  apply mem_segment_iff_wbtw.mpr
  refine ⟨u/t,⟨div_nonneg hu ht.le,(div_le_one ht).mpr h⟩,?_⟩
  simp only [edge,Polygon.edgePath,AffineMap.lineMap_apply_module',add_sub_cancel_right,
    smul_smul,div_mul_cancel₀ _ ht.ne']

/-- At any putative last boundary contact before a gap, compactness and
    simplicity leave only the incoming half-edge in a neighborhood. -/
theorem OutsidePart.forward (b : OutsidePart P B) (hp : SimpleRegion P)
    (he : frontier P = g.boundary ℝ) (hs : SimpleEdges g)
    (i : Fin n) {t s : ℝ} (ht : t ∈ timeSet) (h : edge g i t ∈ frontier B)
    (hle : t ≤ s) (h1 : s ≤ 1) : edge g i s ∈ frontier B := by
  by_contra hn
  let A := Icc t s ∩ (edge g i ⁻¹' frontier B)
  have hc : IsCompact A := isCompact_Icc.inter_right (isClosed_frontier.preimage (edge_cont i))
  obtain ⟨a,⟨⟨hta,has⟩,ha⟩,hm⟩ := hc.exists_isGreatest ⟨t,⟨le_rfl,hle⟩,h⟩
  change edge g i a ∈ frontier B at ha
  have hl := has.lt_of_ne (fun e => hn (e ▸ ha))
  have haI : a ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans hta,hl.trans_le h1⟩
  let k := (finRotate n).symm i
  let q := if a = 0 then g k else g i
  have hne : edge g i a ≠ q := by
    unfold q
    split
    · rename_i e
      rw [e,edge_start]
      have h' := hs.ne k
      simpa only [k,Equiv.apply_symm_apply] using h'.symm
    · rename_i e
      intro h'
      rw [← edge_start (g := g) i] at h'
      exact e (hs i i a 0 haI (by norm_num) h').2
  apply b.no_tip hp ha hne
  suffices ev : ∀ᶠ w in 𝓝 (edge g i a), w ∈ g.boundary ℝ →
      w ∈ frontier B → w ∈ segment ℝ (edge g i a) q from
    ev.mono fun _ h' hw => h' (he ▸ b.border hw) hw
  apply edge_near
  intro j u hu eu
  rcases hs.at_start haI j u hu eu with ⟨eji,eua⟩|⟨hji,_,h0⟩
  · subst j u
    filter_upwards [eventually_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hl)] with v hv hv' hB
    have hvle : v ≤ a := by
      rcases le_total v t with hvt|hvt
      · exact hvt.trans hta
      exact hm ⟨⟨hvt,le_of_lt hv'⟩,hB⟩
    rcases haI.1.eq_or_lt with h0|h0
    · have e : v = a := hvle.antisymm (h0.symm.le.trans hv.1)
      rw [e]
      exact left_mem_segment _ _ _
    · simp only [q,ite_eq_right h0.ne']
      exact edge_initial h0 hv.1 hvle
  · filter_upwards [eventually_mem_nhdsWithin] with v hv _
    have hj : k = j := (finRotate n).symm_apply_eq.mpr hji.symm
    simp only [q,h0,ite_true,hj,edge_start]
    rw [segment_symm,← hji]
    exact edge_segment hv

theorem OutsidePart.full_boundary (b : OutsidePart P B) (hp : SimpleRegion P)
    (hB : B.Nonempty) : frontier B = frontier P := by
  have hnu : B ≠ univ := by
    intro e
    obtain ⟨p,hm⟩ := hp.2.1
    exact Set.disjoint_left.mp b.outside (interior_subset hm) (e.symm ▸ mem_univ p)
  obtain ⟨p,hp'⟩ := nonempty_frontier_iff.mpr ⟨hB,hnu⟩
  obtain ⟨n,hn,g,he,hs⟩ := hp.2.2.2
  have : NeZero n := ⟨by omega⟩
  let _ := Fin.instCommRing n
  have hpm := b.border hp'
  rw [he,Polygon.boundary] at hpm
  obtain ⟨i,hi⟩ := mem_iUnion.mp hpm
  rw [Polygon.edgeSet_eq_image_edgePath] at hi
  obtain ⟨a,ha,rfl⟩ := hi
  have hstart := b.forward hp he hs i ha hp' ha.2 le_rfl
  rw [edge_end] at hstart
  have advance (j : Fin n) (hj : g j ∈ frontier B) (t : ℝ) (ht : t ∈ timeSet) :
      edge g j t ∈ frontier B :=
    b.forward hp he hs j start_mem (by rwa [edge_start]) ht.1 ht.2
  let k := finRotate n i
  have all (m : ℕ) : g (k + (m : Fin n)) ∈ frontier B := by
    induction m with
    | zero => rw [Nat.cast_zero,add_zero]; exact hstart
    | succ m ih =>
      have hstep := advance _ ih 1 end_mem
      rw [edge_end,finRotate_apply] at hstep
      simpa [add_assoc] using hstep
  refine b.border.antisymm ?_
  rw [he,Polygon.boundary]
  apply iUnion_subset
  intro j
  have h := all (j-k).val
  have ej : ((j-k).val : Fin n) = j-k := by ext; simp
  rw [ej,add_sub_cancel] at h
  rw [Polygon.edgeSet_eq_image_edgePath]
  rintro _ ⟨t,ht,rfl⟩
  exact advance j h t ht

#print axioms OutsidePart.full_boundary
end Piercing




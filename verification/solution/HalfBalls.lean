import CoreGeometry
open Set Filter
open scoped Topology
noncomputable section
namespace Piercing

variable {B C D : Set Plane} {p : Plane} {r : ℝ}

theorem shift_inside {U : Set Plane} (hu : IsOpen U) (hp : p ∈ U) (v : Plane) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ U := by
  have hc : Continuous (fun t : ℝ => p + t • v) := by fun_prop
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • v ∈ U :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (hu.eventually_mem (by simpa using hp))
  exact (eventually_mem_nhdsWithin.and h).exists

def sideSet (p : Plane) (r : ℝ) (L : Plane →ₗ[ℝ] ℝ) : Set Plane :=
  Metric.ball p r ∩ {w | L p < L w}

theorem side_closure (L : Plane →ₗ[ℝ] ℝ) (hL : ∃ v, 0 < L v)
    {z : Plane} (hz : z ∈ Metric.ball p r) (e : L z = L p) :
    z ∈ closure (sideSet p r L) := by
  obtain ⟨v,hv⟩ := hL
  rw [mem_closure_iff]
  intro U hu h
  obtain ⟨t,ht,hz'⟩ := shift_inside (hu.inter Metric.isOpen_ball) ⟨h,hz⟩ v
  refine ⟨_,hz'.1,hz'.2,?_⟩
  change L p < L (z+t • v)
  rw [map_add,map_smul,e,smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos ht hv)

theorem side_nonempty (hr : 0 < r) (L : Plane →ₗ[ℝ] ℝ) (hL : ∃ v, 0 < L v) :
    (sideSet p r L).Nonempty :=
  by simpa using mem_closure_iff.mp (side_closure L hL (Metric.mem_ball_self (x := p) hr) rfl) univ isOpen_univ (mem_univ _)

def FlatAt (B : Set Plane) (p : Plane) (r : ℝ) (L : Plane →ₗ[ℝ] ℝ) :=
  ∀ z ∈ Metric.ball p r, z ∈ frontier B → L z = L p

theorem neg_pos_witness {L : Plane →ₗ[ℝ] ℝ} (hL : ∃ v, 0 < L v) : ∃ v, 0 < (-L) v := by
  obtain ⟨v,h⟩ := hL
  exact ⟨-v,by simpa using h⟩

theorem side_full (hb : IsOpen B) (hp : p ∈ closure B) (hr : 0 < r)
    (L : Plane →ₗ[ℝ] ℝ) (hL : ∃ v, 0 < L v) (hf : FlatAt B p r L) :
    sideSet p r L ⊆ B ∨ sideSet p r (-L) ⊆ B := by
  have fill (M : Plane →ₗ[ℝ] ℝ) (hm : FlatAt B p r M) (h : (sideSet p r M ∩ B).Nonempty) :
      sideSet p r M ⊆ B := by
    have cv : Convex ℝ (sideSet p r M) :=
      (convex_ball p r).inter (convex_halfSpace_gt M.isLinear (M p))
    apply cv.isPreconnected.subset_of_closure_inter_subset hb h
    rintro z ⟨hz,ha,hz'⟩
    by_contra hn
    exact (ne_of_lt hz') (hm z ha ⟨hz,by rwa [hb.interior_eq]⟩).symm
  obtain ⟨z,hz,hB⟩ := mem_closure_iff.mp hp _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  rcases lt_trichotomy (L p) (L z) with h|h|h
  · exact Or.inl (fill _ hf ⟨z,⟨hz,h⟩,hB⟩)
  · have he := side_closure L hL hz h.symm
    exact Or.inl (fill _ hf (by rw [inter_comm]; exact mem_closure_iff.mp he B hb hB))
  · have hneg : FlatAt B p r (-L) := fun w hw h' => by simp [hf w hw h']
    exact Or.inr (fill _ hneg ⟨z,⟨hz,show (-L) p < (-L) z by simpa using h⟩,hB⟩)

theorem flat_filled (hb : IsOpen B) (hp : p ∈ frontier B) (hc : p ∈ closure (closure B)ᶜ)
    (hr : 0 < r) (L : Plane →ₗ[ℝ] ℝ) (hL : ∃ v, 0 < L v) (hf : FlatAt B p r L)
    {z : Plane} (hz : z ∈ Metric.ball p r) (he : L z = L p) : z ∈ frontier B := by
  have a := side_closure L hL hz he
  have b := side_closure (-L) (neg_pos_witness hL) hz (by simp [he])
  have hg : FlatAt (closure B)ᶜ p r L := by
    intro w hw h
    rw [frontier_compl] at h
    exact hf w hw (frontier_closure_subset h)
  constructor
  · rcases side_full hb hp.1 hr L hL hf with h|h
    · exact closure_mono h a
    · exact closure_mono h b
  · have h' : z ∈ closure (closure B)ᶜ := by
      rcases side_full isClosed_closure.isOpen_compl hc hr L hL hg with h|h
      · exact closure_mono h a
      · exact closure_mono h b
    rw [closure_compl] at h'
    exact fun h => h' (interior_mono subset_closure h)

theorem no_three_sides (hb : IsOpen B) (hc : IsOpen C) (hd : IsOpen D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D)
    (pb : p ∈ closure B) (pc : p ∈ closure C) (pd : p ∈ closure D)
    (hr : 0 < r) (L : Plane →ₗ[ℝ] ℝ) (hL : ∃ v, 0 < L v)
    (fb : FlatAt B p r L) (fc : FlatAt C p r L) (fd : FlatAt D p r L) : False := by
  obtain ⟨x,hx⟩ := side_nonempty (p := p) hr L hL
  obtain ⟨y,hy⟩ := side_nonempty (p := p) hr (-L) (neg_pos_witness hL)
  have claim {S : Set Plane} (hs : IsOpen S) (ps : p ∈ closure S) (fs : FlatAt S p r L) :
      x ∈ S ∨ y ∈ S := (side_full hs ps hr L hL fs).imp (· hx) (· hy)
  have b := claim hb pb fb
  have c := claim hc pc fc
  have d' := claim hd pd fd
  rw [Set.disjoint_left] at bc bd cd
  tauto

#print axioms flat_filled
#print axioms no_three_sides
end Piercing


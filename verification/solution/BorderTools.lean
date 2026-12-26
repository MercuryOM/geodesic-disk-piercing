import HalfBalls
open Set Filter
open scoped Topology
noncomputable section
namespace Piercing

variable {B P : Set Plane} {p q : Plane} {n : ℕ} {g : Polygon Plane n}

def axis (v : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := det2 v
  map_add' x y := by simp only [det2,PiLp.add_apply]; ring
  map_smul' a x := by simp only [det2,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem axis_pos (h : p ≠ q) : ∃ v, 0 < axis (q-p) v := by
  let w := q-p
  refine ⟨pt (-w 1) (w 0),?_⟩
  change 0 < w 0 * w 0 - w 1 * (-w 1)
  by_contra! he
  have hz : w = 0 := by
    apply PiLp.ext
    intro j
    fin_cases j
    · change w 0 = 0
      nlinarith [sq_nonneg (w 1)]
    · change w 1 = 0
      nlinarith [sq_nonneg (w 0)]
  exact h (sub_eq_zero.mp hz).symm

theorem axis_segment {z : Plane} (hz : z ∈ segment ℝ p q) :
    axis (q-p) z = axis (q-p) p := by
  obtain ⟨a,_,ha⟩ := mem_segment_iff_wbtw.mp hz
  rw [← ha,AffineMap.lineMap_apply_module',map_add,map_smul]
  have e : axis (q-p) (q-p) = 0 := by change det2 _ _ = 0; unfold det2; ring
  rw [e,smul_zero,zero_add]

structure OutsidePart (P B : Set Plane) : Prop where
  opened : IsOpen B
  outside : Disjoint P B
  border : frontier B ⊆ frontier P

theorem OutsidePart.no_tip (b : OutsidePart P B) (hp : SimpleRegion P)
    (h : p ∈ frontier B) (hne : p ≠ q)
    (hs : ∀ᶠ w in 𝓝 p, w ∈ frontier B → w ∈ segment ℝ p q) : False := by
  have hside : interior P ⊆ (closure B)ᶜ := by
    intro z hz hz'
    obtain ⟨a,ha,ha'⟩ := mem_closure_iff.mp hz' _ isOpen_interior hz
    exact Set.disjoint_left.mp b.outside (interior_subset ha) ha'
  have hc : p ∈ closure (closure B)ᶜ := by
    apply closure_mono hside
    rw [hp.2.2.1]
    exact frontier_subset_iff_isClosed.mpr hp.1.isClosed (b.border h)
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp hs
  have hf : FlatAt B p r (axis (q-p)) := fun _ hw h' => axis_segment (he hw h')
  obtain ⟨a,ha,hz⟩ := shift_inside Metric.isOpen_ball (Metric.mem_ball_self (x := p) hr) (p-q)
  have e : axis (q-p) (p+a • (p-q)) = axis (q-p) p := by
    rw [map_add,map_smul]
    have e' : axis (q-p) (p-q) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact (axis_segment (right_mem_segment ℝ p q)).symm
    rw [e',smul_zero,add_zero]
  have hz' := flat_filled b.opened h hc hr _ (axis_pos hne) hf hz e
  obtain ⟨t,ht,et⟩ := mem_segment_iff_wbtw.mp (he hz hz')
  rw [AffineMap.lineMap_apply_module',add_comm] at et
  have eq : (t+a) • (q-p) = (0 : Plane) := by
    rw [add_smul,← sub_neg_eq_add,← smul_neg,neg_sub,sub_eq_zero]
    exact add_left_cancel et
  exact (smul_ne_zero (add_pos_of_nonneg_of_pos ht.1 ha).ne' (sub_ne_zero.mpr hne.symm)) eq

def SimpleEdges (g : Polygon Plane n) :=
  ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
    g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u

abbrev edge (g : Polygon Plane n) (i : Fin n) := g.edgePath ℝ i

theorem edge_start (i : Fin n) : edge g i 0 = g i := by simp [edge,Polygon.edgePath]
theorem edge_end (i : Fin n) : edge g i 1 = g (finRotate n i) := by simp [edge,Polygon.edgePath]
theorem edge_cont (i : Fin n) : Continuous (edge g i) := by
  simp only [edge,Polygon.edgePath]
  fun_prop

theorem SimpleEdges.ne (hs : SimpleEdges g) (i : Fin n) : g i ≠ g (finRotate n i) := by
  intro h
  have a : edge g i 0 = edge g i (1/2) := by
    rw [edge_start]
    simp [edge,Polygon.edgePath,h]
  have eq := (hs i i 0 (1/2) (by norm_num) (by norm_num) a).2
  norm_num at eq

theorem SimpleEdges.at_start (hs : SimpleEdges g) {i : Fin n} {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) (j : Fin n) (u : ℝ) (hu : u ∈ timeSet)
    (e : edge g j u = edge g i t) :
    (j = i ∧ u = t) ∨ (finRotate n j = i ∧ u = 1 ∧ t = 0) := by
  rcases hu.2.eq_or_lt with h|h
  · subst u
    rw [edge_end,← edge_start] at e
    obtain ⟨h1,h2⟩ := hs _ _ _ _ (by norm_num) ht e
    exact Or.inr ⟨h1,rfl,h2.symm⟩
  exact Or.inl (hs _ _ _ _ ⟨hu.1,h⟩ ht e)

/-- Transfer a property near all parameter preimages through a finite compact cover. -/
theorem edge_near (g : Polygon Plane n) (p : Plane) (D : Plane → Prop)
    (h : ∀ i t, t ∈ timeSet → edge g i t = p →
      ∀ᶠ u in 𝓝[timeSet] t, D (edge g i u)) :
    ∀ᶠ w in 𝓝 p, w ∈ g.boundary ℝ → D w := by
  let A (i : Fin n) := {u ∈ timeSet | ¬ D (edge g i u)}
  have hcl (i : Fin n) : IsClosed (edge g i '' closure (A i)) := by
    have hk : IsCompact (closure (A i)) := isCompact_Icc.of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ a => a.1) isClosed_Icc)
    exact (hk.image (edge_cont i)).isClosed
  have ex (i : Fin n) : p ∉ edge g i '' closure (A i) := by
    rintro ⟨t,ht,e⟩
    have ht' : t ∈ timeSet := closure_minimal (show A i ⊆ timeSet from fun _ a => a.1) isClosed_Icc ht
    have ev := eventually_nhdsWithin_iff.mp (h i t ht' e)
    obtain ⟨u,hu,ha⟩ := mem_closure_iff_nhds.mp ht _ ev
    exact ha.2 (hu ha.1)
  have ev : ∀ᶠ w in 𝓝 p, ∀ i, w ∉ edge g i '' closure (A i) :=
    eventually_all.mpr fun i => (hcl i).isOpen_compl.eventually_mem (ex i)
  filter_upwards [ev] with w hw hb
  obtain ⟨i,hi⟩ := mem_iUnion.mp hb
  rw [Polygon.edgeSet_eq_image_edgePath] at hi
  obtain ⟨u,hu,rfl⟩ := hi
  by_contra hn
  exact hw i ⟨u,subset_closure ⟨hu,hn⟩,rfl⟩

#print axioms OutsidePart.no_tip
#print axioms edge_near
end Piercing


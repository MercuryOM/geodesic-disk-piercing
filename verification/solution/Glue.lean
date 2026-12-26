import Geodesic
open Set Filter
open scoped Topology
namespace Piercing

/-- All sufficiently close parameters share a closed piece with t.
    No interval or connectedness restriction is placed on a piece. -/
theorem finite_glue {ι : Type} [Finite ι] (S : ι → Set ℝ) (hS : ∀ i, IsClosed (S i))
    (hc : ∀ t ∈ timeSet, ∃ i, t ∈ S i) (g : ℝ → Plane) (K : ℝ) (hk : 0 ≤ K)
    (h : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, dist (g a) (g b) ≤ K * dist a b) :
    dist (g 0) (g 1) ≤ K := by
  have loc (t : ℝ) : ∃ δ > 0, ∀ s ∈ timeSet, dist s t < δ →
      dist (g s) (g t) ≤ K * dist s t := by
    have ev : ∀ᶠ s in 𝓝 t, ∀ i, s ∈ S i → t ∈ S i := by
      rw [eventually_all]
      intro i
      by_cases ht : t ∈ S i
      · exact Eventually.of_forall fun _ _ => ht
      filter_upwards [(hS i).isOpen_compl.mem_nhds ht] with s hs hs'
      exact (hs hs').elim
    obtain ⟨δ,hδ,hE⟩ := Metric.mem_nhds_iff.mp ev
    refine ⟨δ,hδ,?_⟩
    intro s hs hd
    obtain ⟨i,hi⟩ := hc s hs
    exact h i s hi t (hE hd i hi)
  have cont : ContinuousOn g timeSet := by
    intro t _
    obtain ⟨δ,hδ,hl⟩ := loc t
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hpos : 0 < K+1 := by linarith
    refine ⟨min δ (ε/(K+1)),lt_min hδ (div_pos hε hpos),?_⟩
    intro s hs hd
    obtain ⟨a,b⟩ := lt_min_iff.mp hd
    exact lt_of_le_of_lt (hl _ hs a) (by linarith [(lt_div_iff₀ hpos).mp b,dist_nonneg (x:=s) (y:=t)])
  let A := {t ∈ timeSet | dist (g 0) (g t) ≤ K*t}
  have H : IsCompact A := by
    have hl : ContinuousOn (fun t => dist (g 0) (g t)) timeSet :=
      (show Continuous (fun p : Plane => dist (g 0) p) by fun_prop).comp_continuousOn cont
    have hcl : IsClosed A := isClosed_Icc.isClosed_le hl (by fun_prop)
    exact isCompact_Icc.of_isClosed_subset hcl fun _ ht => ht.1
  obtain ⟨t,⟨ht,he⟩,hm⟩ := H.exists_isGreatest ⟨0,start_mem,by simp⟩
  rcases ht.2.eq_or_lt with e|e
  · simpa [e] using he
  obtain ⟨δ,hδ,hl⟩ := loc t
  obtain ⟨s,a,b⟩ := exists_between (lt_min e (show t < t+δ by linarith))
  obtain ⟨hs,hs'⟩ := lt_min_iff.mp b
  have hI : s ∈ timeSet := ⟨ht.1.trans a.le,hs.le⟩
  have hst := hl s hI (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr a.le)]; linarith)
  rw [dist_comm (g s),Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr a.le)] at hst
  exact (not_le.mpr a (hm ⟨hI,by linarith [dist_triangle (g 0) (g t) (g s)]⟩)).elim

#print axioms finite_glue
end Piercing

import Peak
open Set Filter
open scoped Topology
namespace Piercing
variable {P S : Set Plane} {x y a b v : Plane} {H : Plane →ₗ[ℝ] ℝ}

/-- Truncate a visible initial step, retaining metric betweenness. -/
theorem trim_step (hp : SimpleRegion P) (hv : v ∈ P) (hx : x ∈ P)
    (h : Step P v x a) {t : ℝ} (ht : t ∈ timeSet) :
    linePt v a t ∈ P ∧ way P v x (linePt v a t) := by
  let p := linePt v a t
  have hm : p ∈ P := h.vis ht
  have bw : Wbtw ℝ v p a := line_between _ _ ht
  have h1 : Visible P v p := visible_iff.mpr (((convex_segment v a).segment_subset
    (left_mem_segment ℝ v a) bw.mem_segment).trans (visible_iff.mp h.vis))
  have h2 : Visible P p a := visible_iff.mpr (((convex_segment v a).segment_subset
    bw.mem_segment (right_mem_segment ℝ v a)).trans (visible_iff.mp h.vis))
  have e : way P v a p := by
    unfold way
    rw [h1.eq_dist,h2.eq_dist,h.vis.eq_dist]
    exact dist_add_dist_eq_iff.mpr bw
  exact ⟨hm,((show way P v x a from h.eq).left e hp hv hx h.mem hm).1⟩

theorem short_step (v a : Plane) {r : ℝ} (hr : 0 < r) :
    ∃ t ∈ timeSet, 0 < t ∧ linePt v a t ∈ Metric.ball v r := by
  have hc : Continuous (linePt v a) := by unfold linePt; fun_prop
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), linePt v a t ∈ Metric.ball v r :=
    (hc.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
      (Metric.isOpen_ball.eventually_mem (by simpa using (Metric.mem_ball_self (x := v) hr)))
  have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨t,ht,h1,h2⟩ := (eventually_mem_nhdsWithin.and (hlt.and he)).exists
  exact ⟨t,⟨le_of_lt ht,h1.le⟩,ht,h2⟩

theorem peak_gap (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) (hv : v ∈ P)
    (hv' : way P x y v) (ha : Step P v x a) (hb : Step P v y b)
    (hS : S.Finite) (ha' : H a < H v) (hb' : H b < H v)
    (hm : ∀ w ∈ S, w ≠ v → H w < H v) :
    ∃ z ∉ P, H z < H v ∧ (∀ w ∈ S, w ≠ v → H w < H z) ∧
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z ∈ segment ℝ (linePt v a s) (linePt v b t) := by
  obtain ⟨r,hr,hnear⟩ := close_high hS H hm
  obtain ⟨s,hs,hs',hsb⟩ := short_step v a hr
  obtain ⟨t,ht,ht',htb⟩ := short_step v b hr
  let u := linePt v a s
  let w := linePt v b t
  obtain ⟨hu,hu'⟩ := trim_step hp hv hx ha hs
  obtain ⟨hw,hw'⟩ := trim_step hp hv hy hb ht
  have mid : way P u w v := by
    have e : way P u y v := (hv'.left hu'.rev hp hx hy hv hu).2
    exact (e.rev.left hw'.rev hp hy hu hv hw).2.rev
  have low : segment ℝ u w ⊆ {q | H q < H v} := by
    apply (convex_halfSpace_lt H.isLinear (H v)).segment_subset
    · change H (linePt v a s) < H v
      rw [linePt,map_add,map_smul,map_sub,smul_eq_mul]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hs' (sub_neg.mpr ha'))
    · change H (linePt v b t) < H v
      rw [linePt,map_add,map_smul,map_sub,smul_eq_mul]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht' (sub_neg.mpr hb'))
  have hn : ¬ segment ℝ u w ⊆ P := by
    intro e
    have hvis : Visible P u w := visible_iff.mpr e
    have bt := (flat_split hp hu hv hw mid hvis.eq_dist).1
    exact (lt_irrefl (H v)) (low bt.mem_segment)
  obtain ⟨z,hz,hnz⟩ := not_subset.mp hn
  have hz' := (convex_ball v r).segment_subset hsb htb hz
  exact ⟨z,hnz,low hz,hnear _ hz',s,t,hs',ht',hz⟩

#print axioms peak_gap
end Piercing


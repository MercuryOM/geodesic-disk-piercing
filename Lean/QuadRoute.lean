import QuadHit
open Set Metric
namespace Piercing.Long
variable {P : Set Plane} {o a q p e z : Plane} {t s ρ B m D r : ℝ}

theorem see (cl : Clearance P o ρ B) {x y : Plane} (hx : dist o x ≤ B) (hy : dist o y ≤ B) :
    Visible P x y := by
  apply visible_iff.mpr
  apply Subset.trans _ cl.inner
  apply (convex_closedBall o B).segment_subset <;> rwa [mem_closedBall,dist_comm]

theorem cut (g : SimpleRegion P) (cl : Clearance P o ρ B)
    (ha : a ∈ P) (h : Passage P o q e t) (ht : t ≤ B) :
    ∃ z ∈ P, dist o z ≤ B ∧ dist q z + d P z a = d P q a ∧ (z=a ∨ dist o z = B) := by
  have hq : dist o q ≤ B := h.vis.eq_dist.symm.trans_le (h.len.trans_le ht)
  rcases le_total (dist o a) B with h0|h0
  · exact ⟨a,ha,h0,by rw [d_self ha,add_zero,(see cl hq h0).eq_dist],.inl rfl⟩
  obtain ⟨f,hf⟩ := exists_geodesic g h.mem ha
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (fun w => dist o (f w)) timeSet from (show Continuous (fun z : Plane => dist o z) by fun_prop).comp_continuousOn (hf.continuous g))
    (show B ∈ Icc (dist o (f 0)) (dist o (f 1)) by rw [hf.start,hf.finish];exact ⟨hq,h0⟩)
  change dist o (f w) = B at he
  have es := hf.split start_mem hw end_mem hw.1 hw.2
  rw [hf.start,hf.finish,(see cl hq he.le).eq_dist] at es
  exact ⟨f w,hf.inside hw,he.le,es,.inr he⟩

theorem route (g : SimpleRegion P) (cl : Clearance P o ρ B) (ho : o ∈ P)
    (ha : a ∈ P) (hz : 0 < d P o a-r) (hr : 0 ≤ r)
    (h : Passage P o q e t) (hs : t ≤ s) (hb : s ≤ B)
    (hm : 0 ≤ m) (hq : d P a q ≤ r-m)
    (near : D ≤ r) (far : D ≤ B) (test : t*(s-t) ≤ m*(2*D-m)) :
    o+s • e ∈ geoDisk P a r := by
  have ht := h.pos
  have he := h.unit
  have hp : dist o (o+s • e) ≤ B := by
    rwa [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (ht.le.trans hs)]
  obtain ⟨z,hzP,hzB,es,alt⟩ := cut g cl ha h (hs.trans hb)
  have vz := see cl hp hzB
  have pP : o+s • e ∈ P := by simpa using vz start_mem
  let r' := r-d P z a
  have hi : dist q z ≤ r'-m := by
    unfold r'
    rw [d_symm P q a] at es
    linarith only [es,hq]
  have vz' := see cl (show dist o o ≤ B by rw [dist_self];exact ht.le.trans (hs.trans hb)) hzB
  have low : r' ≤ dist o z := by
    unfold r'
    rw [← vz'.eq_dist]
    linarith only [d_triangle g ho hzP ha,hz]
  have F0 : 0 ≤ F s t m (dist o z) r' := by
    rcases alt with eq|eq
    · have er : r' = r := by unfold r';rw [eq,d_self ha,sub_zero]
      apply quad_near ht hs (er.symm ▸ hr) low
      rw [er];linarith only [test,mul_le_mul_of_nonneg_left near hm]
    have hdist := dist_triangle o q z
    rw [← h.vis.eq_dist,h.len] at hdist
    rw [eq] at low ⊢
    apply quad_far ht hs hb hm low (by linarith only [hdist,eq,hi])
    linarith only [test,mul_le_mul_of_nonneg_left far hm]
  have hit := via_chord he h.ray (add_sub_cancel_left o (s • e)) ht hs hm hi F0
  rw [← vz.eq_dist,d_symm] at hit
  unfold r' at hit
  have tr := d_triangle g ha hzP pP
  rw [d_symm P a z] at tr
  exact (disk_iff g ha hr).mpr ⟨pP,by linarith only [tr,hit]⟩

#print axioms route
end Piercing.Long



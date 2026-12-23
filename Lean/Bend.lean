import Straight
open Set
namespace Piercing
variable {P V : Set Plane} {x y : Plane} {f : ℝ → Plane}

theorem Geodesic.first_stop (hf : Geodesic P x y f) (hp : SimpleRegion P)
    (hv : Corners P V) (hne : x ≠ y) :
    ∃ t ∈ timeSet, 0 < t ∧ Visible P x (f t) ∧ (t = 1 ∨ f t ∈ V) ∧
      ∀ b ∈ timeSet, Visible P x (f b) → b ≤ t := by
  have hx := hf.inside start_mem
  rw [hf.start] at hx
  have hc := hf.continuous hp
  let A := {t ∈ timeSet | d P x (f t) ≤ dist x (f t)}
  have hA : IsCompact A := by
    have hcl : IsClosed A := isClosed_Icc.isClosed_le
      ((continuous_distance hp hx).comp hc hf.inside)
      ((show Continuous (fun y : Plane => dist x y) by fun_prop).comp_continuousOn hc)
    exact isCompact_Icc.of_isClosed_subset hcl fun _ h => h.1
  have iffA {t : ℝ} (ht : t ∈ timeSet) : t ∈ A ↔ Visible P x (f t) := by
    rw [visible_eq hp hx (hf.inside ht)]
    exact ⟨fun h => h.2.antisymm (euclidean_le hp hx (hf.inside ht)),fun h => ⟨ht,h.le⟩⟩
  obtain ⟨ε,hε,hv0⟩ := locally_visible hp x
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp (hc 0 start_mem) ε hε
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hδ zero_lt_one)
  have haI : a ∈ timeSet := ⟨ha.le,(lt_min_iff.mp ha').2.le⟩
  have haX := hnear haI (by rw [Real.dist_eq,sub_zero,abs_of_pos ha]; exact (lt_min_iff.mp ha').1)
  rw [hf.start] at haX
  have haA := (iffA haI).mpr (hv0 _ haX (hf.inside haI))
  obtain ⟨t,ht,hm⟩ := hA.exists_isGreatest ⟨a,haA⟩
  have htI : t ∈ timeSet := ht.1
  have ht0 := ha.trans_le (hm haA)
  have vis := (iffA htI).mp ht
  refine ⟨t,htI,ht0,vis,?_,fun b hb v => hm ((iffA hb).mpr v)⟩
  by_contra! h
  have ht1 := htI.2.lt_of_ne h.1
  obtain ⟨r,hr,hloc⟩ := hv.2.2 _ h.2
  obtain ⟨s,hs,hn⟩ := Metric.continuousWithinAt_iff.mp (hc t htI) r hr
  obtain ⟨u,hu,hu'⟩ := exists_between (show max 0 (t-s) < t by rw [max_lt_iff]; exact ⟨ht0,by linarith⟩)
  obtain ⟨b,hb,hb'⟩ := exists_between (show t < min 1 (t+s) by rw [lt_min_iff]; exact ⟨ht1,by linarith⟩)
  obtain ⟨hu0,hut⟩ := max_lt_iff.mp hu
  obtain ⟨hb1,hbt⟩ := lt_min_iff.mp hb'
  have huI : u ∈ timeSet := ⟨hu0.le,hu'.le.trans htI.2⟩
  have hbI : b ∈ timeSet := ⟨htI.1.trans hb.le,hb1.le⟩
  have huN := hn huI (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have hbN := hn hbI (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have v := hloc _ ⟨hf.inside huI,huN⟩ _ ⟨hf.inside hbI,hbN⟩
  have eg := hf.euclidean_glue hp hne huI htI hbI hu' hb.le
    (by rw [hf.start]; exact vis.eq_dist) v.eq_dist
  rw [hf.start] at eg
  exact (not_le.mpr hb) (hm ⟨hbI,eg.le⟩)

theorem through_vertex (hp : SimpleRegion P) (hv : Corners P V)
    (hx : x ∈ P) (hy : y ∈ P) (hn : ¬ Visible P x y) :
    ∃ v ∈ V, v ≠ x ∧ Visible P x v ∧ dist x v + d P v y = d P x y := by
  have hne : x ≠ y := by
    rintro rfl
    exact hn ((visible_eq hp hx hx).mpr (by rw [d_self hx,dist_self]))
  obtain ⟨f,hf⟩ := exists_geodesic hp hx hy
  obtain ⟨t,ht,ht0,vis,e,_⟩ := hf.first_stop hp hv hne
  rcases e with et|ev
  · rw [et,hf.finish] at vis
    exact (hn vis).elim
  refine ⟨f t,ev,?_,vis,?_⟩
  · intro he
    have h := hf.from_start ht
    rw [he,d_self hx] at h
    exact (mul_pos ht0 ((dist_pos.mpr hne).trans_le (euclidean_le hp hx hy))).ne h
  · have h := hf.split start_mem ht end_mem ht.1 ht.2
    rwa [hf.start,hf.finish,vis.eq_dist] at h

#print axioms Geodesic.first_stop
#print axioms through_vertex
end Piercing


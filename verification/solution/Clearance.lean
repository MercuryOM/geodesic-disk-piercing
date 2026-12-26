import Descent
open Set Metric
namespace Piercing
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane}

theorem Minimum.buffer (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hu : u ∈ activeSet P c R o ρ F) (hv : v ∈ activeSet P c R o ρ F)
    (hw : w ∈ activeSet P c R o ρ F) (hs : Surround u v w) :
    ∃ b > ρ, closedBall o b ⊆ P := by
  obtain ⟨h1,f1⟩ := m.closed_fan hF hu hv hs.1
  obtain ⟨h2,f2⟩ := m.closed_fan hF hv hw hs.2.1
  obtain ⟨h3,f3⟩ := m.closed_fan hF hw hu hs.2.2
  refine ⟨_,lt_min h1 (lt_min h2 h3),?_⟩
  intro p hp
  rw [mem_closedBall,dist_eq_norm,le_min_iff,le_min_iff] at hp
  suffices o + (p-o) ∈ P by rwa [add_sub_cancel] at this
  rcases hs.cover (p-o) with a|a|a
  · exact f1 _ a hp.1
  · exact f2 _ a hp.2.1
  · exact f3 _ a hp.2.2

structure Clearance (P : Set Plane) (o : Plane) (ρ B : ℝ) : Prop where
  strict : ρ < B
  inner : closedBall o B ⊆ P
  attained : ∃ p ∈ frontier P, dist o p = B
  lower : ∀ p ∈ frontier P, B ≤ dist o p

theorem Clearance.open_ball (h : Clearance P o ρ B) : ball o B ⊆ interior P :=
  interior_maximal (ball_subset_closedBall.trans h.inner) isOpen_ball

theorem boundary_exists (hp : SimpleRegion P) : (frontier P).Nonempty := by
  obtain ⟨_,_,_,n,hn,g,e,_⟩ := hp
  let i : Fin n := ⟨0,by omega⟩
  rw [e,Polygon.boundary]
  refine ⟨g i,mem_iUnion.mpr ⟨i,?_⟩⟩
  rw [Polygon.edgeSet_eq_image_edgePath]
  exact ⟨0,start_mem,edge_start i⟩

theorem clearance_of_buffer (hp : SimpleRegion P) (ho : o ∈ P) {b : ℝ}
    (hb : ρ < b) (h : closedBall o b ⊆ P) : ∃ B, Clearance P o ρ B := by
  have sub := hp.1.isClosed.frontier_subset
  have hc := hp.1.of_isClosed_subset isClosed_frontier sub
  obtain ⟨p,hm,he⟩ := hc.exists_isMinOn (boundary_exists hp)
    (show Continuous (dist o) by fun_prop).continuousOn
  have low : b ≤ dist o p := by
    by_contra! hn
    have hi : ball o b ⊆ interior P := interior_maximal (ball_subset_closedBall.trans h) isOpen_ball
    exact hm.2 (hi (by rwa [mem_ball,dist_comm]))
  refine ⟨dist o p,hb.trans_le low,?_,⟨p,hm,rfl⟩,fun _ ha => he ha⟩
  intro q hq
  rw [mem_closedBall,dist_comm] at hq
  by_contra hn
  obtain ⟨t,ht,hf,_,_⟩ := first_border hp.1.isClosed ho
    (show q ∉ interior P from fun h' => hn (interior_subset h'))
  have ht1 : t < 1 := ht.2.lt_of_ne (by intro e;rw [e,line_one] at hf;exact hn (sub hf))
  have hne : o ≠ q := fun e => hn (e ▸ ho)
  have hD := line_dist o q 0 t
  rw [line_zero,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at hD
  have hlt : t * dist o q < dist o q := mul_lt_of_lt_one_left (dist_pos.mpr hne) ht1
  exact (he hf).not_gt (hD.trans_lt (hlt.trans_le hq))

theorem Minimum.clearance [Finite ι] (m : Minimum P c R o ρ) : ∃ B, Clearance P o ρ B := by
  obtain ⟨F,hF,_⟩ := radial_map m.region m.origin
  obtain ⟨u,hu,v,hv,w,hw,hs⟩ := m.three hF
  obtain ⟨b,hb,h⟩ := m.buffer hF hu hv hw hs
  exact clearance_of_buffer m.region m.origin hb h

theorem Clearance.interior (h : Clearance P o ρ B) (hρ : 0 < ρ) : o ∈ interior P :=
  h.open_ball (mem_ball_self (hρ.trans h.strict))

theorem Clearance.disk (h : Clearance P o ρ B) (hp : SimpleRegion P) (ho : o ∈ P)
    {r : ℝ} (hr : 0 ≤ r) (hle : r ≤ B) :
    geoDisk P o r = closedBall o r := by
  ext x
  rw [disk_iff hp ho hr,mem_closedBall,dist_comm]
  constructor
  · rintro ⟨hx,he⟩
    exact (euclidean_le hp ho hx).trans he
  intro hx
  have hm : x ∈ closedBall o B := by rw [mem_closedBall,dist_comm];exact hx.trans hle
  have vis : Visible P o x := visible_iff.mpr
    (((convex_closedBall o B).segment_subset (mem_closedBall_self (hr.trans hle)) hm).trans h.inner)
  exact ⟨h.inner hm,vis.eq_dist.trans_le hx⟩

#print axioms Minimum.clearance
#print axioms Clearance.disk
end Piercing

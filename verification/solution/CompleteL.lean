import FrameL
import RowsL
import LabelsL
import ApplyA
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w : Plane} {ρ B h : ℝ} {F : Plane → Plane}

theorem complete_L [Finite ι] (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) (kp : 0 < gapK u v) (hk : gapK u v < 0.13)
    (_b : B < 4*ρ) (_cut : B < ρ/gapK u v) (minimum : GapMin P c r o ρ F u v h)
    (kl : gapK u v ≤ h) (high : h < 19/44) (size : 25*ρ/(11*(1-h)) < B) :
    HasPlan P c r o ρ F := by
  obtain ⟨R,row,lo,hi⟩ := choose_L (kp.trans_le kl) high
  obtain ⟨⟨j,⟨hj,e,he,dir,fan⟩,eq⟩,least⟩ := minimum
  have m := s.minimum
  have D := m.directions s.radial
  have hp := m.positive
  have hd := (hp.trans_le (m.radii j)).trans hj
  obtain ⟨ll,lh,hh⟩ := row.range
  have ht : R.R.H < 1 := by linarith
  have small : ρ*R.B ≤ B := by
    rw [row.span.1,← mul_div_assoc,mul_comm ρ]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith)
      (by linarith : 11*(1-h) ≤ 11*(1-R.R.L))).trans size.le
  have neg := fan_positive (D.units _ s.first) (D.units _ s.second)
    (D.nonopp _ s.first _ s.second) fan (neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [he];norm_num)))
  rw [inner_neg_right,inner_add_left] at neg
  have left (x : Plane) (hx : x ∈ activeSet P c r o ρ F) : -R.R.H ≤ ⟪x,e⟫ := by
    obtain ⟨i,contact⟩ := hx
    have proj := m.support_bound s.radial contact.2.1 contact.2.2 contact.1 j
    rw [dir,real_inner_smul_right] at proj
    apply le_of_mul_le_mul_left _ hd
    linarith only [proj,(div_le_iff₀ hd).mp (eq.trans_le hi)]
  have eu := left u s.first
  have ev := left v s.second
  have ax : |⟪u,e⟫| ≤ R.R.H := abs_le.mpr ⟨eu,by linarith⟩
  have bx : |⟪v,e⟫| ≤ R.R.H := abs_le.mpr ⟨ev,by linarith⟩
  obtain ⟨C,sc,axis,sub,a,ha,b,hb,al,bl,ay,by',strong⟩ :=
    frame_L s fail hk row (kl.trans hi) small he fan ax bx
  have virt := virtual_rate s he dir hj ht (eq.trans_le hi)
  rw [← row.ratio] at virt
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨f,E⟩ := envelope (fun i => F (c i)) r
  have one : ∀ X, C.ρ ≤ f X := E.constant (by rw [sc];exact m.radii)
  have norm : ∀ X, ‖X‖-C.ρ ≤ f X := by
    have h (i : ι) : dist (F (c i)) 0 ≤ r i+C.ρ := by
      rw [dist_zero_right,s.radial.norm m.region m.origin (m.centers i),sc,d_symm]
      linarith only [m.bound i]
    simpa only [dist_zero_right] using E.distance h
  have ref : ∀ X, dist X ((C.ρ*R.R.A) • C.e)-C.ρ*R.R.A ≤ f X := by
    apply E.distance
    intro i
    rw [sc,axis]
    simpa using virt i
  have proj (x : Plane) (hx : x ∈ activeSet P c r o ρ F) :
      ∀ i, C.ρ-⟪x,F (c i)⟫ ≤ r i := by
    obtain ⟨i,hx⟩ := hx
    rw [sc]
    exact m.support_bound s.radial hx.2.1 hx.2.2 hx.1
  have ha' := D.units _ ha
  have hb' := D.units _ hb
  have rat : ∀ X, 0 ≤ C.Xc X → min ‖X‖ (C.ρ+R.R.L*‖X‖) ≤ f X := by
    apply Chart.rate_L row E (fun i => Chart.support_estimate row al bl ay by' _ _
      (proj a ha i) (proj b hb i))
    intro i
    rw [s.radial.norm m.region m.origin (m.centers i),sc]
    intro miss front
    obtain ⟨g,hg,gi⟩ := m.direction s.radial (sub_pos.mpr miss)
    have dp := (hp.trans_le (m.radii i)).trans miss
    rw [gi,Chart.Xc,axis,real_inner_smul_left,mul_comm] at front
    have fg := within_gap he (D.units _ s.first) (D.units _ s.second) hg s.surrounds.1
      fan ax bx (le_of_mul_le_mul_left front dp)
    have h1 := lo.trans (least i ⟨miss,g,hg,gi,fg⟩)
    linarith only [(le_div_iff₀ dp).mp h1]
  have pa : 0 < R.R.A := by rw [row.ratio];exact one_div_pos.mpr (sub_pos.mpr ht)
  have lab := Chart.labels_L row.flags.1 row.flags.2 hb' strong pa (ll.trans lh)
    row.safe.1 (abs_le.mp al).1 (abs_le.mp al).2 ay (abs_le.mp bl).1 (abs_le.mp bl).2 by'
    (E.support ha' (proj a ha)) (E.support hb' (proj b hb)) one norm ref rat
  have loss := Chart.loss_regular (C:=C) row.flags.1 norm ref
  have bp := zero_lt_one.trans_le row.radius.1
  have origin : o ∈ interior (C.region o R) :=
    interior_maximal (ball_subset_closedBall.trans Chart.region_ball) isOpen_ball
      (mem_ball_self (mul_pos C.pos bp))
  rw [← sc]
  exact C.plan row.near row.far lab (Chart.cut_L row) loss Chart.region_convex origin sub
    (fun i => Chart.region_ball (stations_inner bp.le row.sites i))
    (fun X => C.pos.le.trans (one X)) E.lip E.low

#print axioms complete_L
end Piercing.Simplified

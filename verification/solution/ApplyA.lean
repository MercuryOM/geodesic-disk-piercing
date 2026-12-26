import LabelsA
import SupportA
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified

structure ARow (R : Layout) : Prop where
  near : AllEdges R.R R.p
  far : R.DirectionsOK
  flags : R.R.tri = false ∧ R.R.ext = false ∧ R.R.strong = true
  range : 0 ≤ R.R.L ∧ R.R.L ≤ R.R.H ∧ R.R.H < 1
  safe : 0 ≤ R.R.T ∧ R.R.T^2 ≤ 1-R.R.H^2
  ratio : R.R.A = 1/(1-R.R.H)
  radius : 1 ≤ R.B ∧ R.B ≤ 16 ∧ R.R.A ≤ R.B
  sites : ∀ i, (R.p i).1^2+(R.p i).2^2 ≤ R.B^2

variable {R : Layout} {C : Chart} {o : Plane}
theorem cut_A (row : ARow R) :
    C.CutBound R o (closedBall o (C.ρ*R.B)) := by
  intro u n b t z L hu ht h1 hx hy hl hz
  have one := row.radius.1
  have bp := zero_lt_one.trans_le one
  have ha : 0 < R.R.A := by rw [row.ratio];exact one_div_pos.mpr (sub_pos.mpr row.range.2.2)
  refine ⟨R.B,bp,row.radius.2.1,?_,?_,?_⟩
  · rcases hz with h|⟨h,hz⟩
    · exact h.trans_le one
    have pos : 0 ≤ X t := div_nonneg (by nlinarith) (by positivity)
    simp only [row.flags.1,Bool.false_eq_true,ite_false,h,signedX,signCoord,ite_true] at hz
    exact hz.trans_le ((mul_le_of_le_one_right ha.le (by linarith)).trans row.radius.2.2)
  · simpa [Layout.Allowed,row.flags.1,row.flags.2.1] using hl
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hu,mul_one,
    Real.norm_eq_abs,abs_of_pos (mul_pos C.pos bp)]

theorem stations_inner (bp : 0 ≤ R.B)
    (sites : ∀ i, (R.p i).1^2+(R.p i).2^2 ≤ R.B^2) (i : Fin 4) :
    o+C.sites R.p i ∈ closedBall o (C.ρ*R.B) := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,Chart.sites,Chart.loc_norm]
  exact mul_le_mul_of_nonneg_left (len_le ⟨bp,sites i⟩) C.pos.le

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {u v w : Plane} {ρ B H h : ℝ} {F : Plane → Plane}

theorem virtual_rate (s : Supported P c r o ρ B F u v w)
    {j : ι} {e : Plane} (he : ‖e‖ = 1) (dir : F (c j) = d P o (c j) • e)
    (hj : r j < d P o (c j)) (ht : H < 1)
    (upper : rate P o (c j) (r j) ρ ≤ H) :
    Virtual c r F e (ρ*(1/(1-H))) 0 := by
  have pos := s.minimum.positive
  have hd := (pos.trans_le (s.minimum.radii j)).trans hj
  have hz := sub_pos.mpr hj
  apply s.minimum.virtual_scaled s.radial he dir rfl hz.le
  rw [mul_one_div,div_le_div_iff₀ (add_pos pos hz) (sub_pos.mpr ht)]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp upper) pos.le]

theorem apply_A [Finite ι] (s : Supported P c r o ρ B F u v w)
    (minimum : GlobMin P c r o ρ h) (row : ARow R)
    (lo : R.R.L ≤ h) (hi : h ≤ R.R.H) (size : ρ*R.B ≤ B) : HasPlan P c r o ρ F := by
  obtain ⟨⟨j,hj,eq⟩,least⟩ := minimum
  have m := s.minimum
  have hp := m.positive
  have hd := (hp.trans_le (m.radii j)).trans hj
  obtain ⟨e,he,dir⟩ := m.direction s.radial (sub_pos.mpr hj)
  obtain ⟨ll,lh,hh⟩ := row.range
  obtain ⟨C,sc,axis,a,ha,b,hb,al,ah,ay,bl,bh,by'⟩ :=
    supports_A s he dir hd (eq.trans_le hi) (ll.trans lh) hh row.safe.1 row.safe.2
  have virt := virtual_rate s he dir hj hh (eq.trans_le hi)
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
  have sup (x : Plane) (hx : x ∈ activeSet P c r o ρ F) :
      ∀ X, C.ρ-⟪x,X⟫ ≤ f X := by
    obtain ⟨i,hx⟩ := hx
    apply E.support hx.2.1
    rw [sc]
    exact m.support_bound s.radial hx.2.1 hx.2.2 hx.1
  have rat : ∀ X, min ‖X‖ (C.ρ+R.R.L*‖X‖) ≤ f X := by
    apply E.rate ll (lh.trans hh.le)
    intro i
    rw [s.radial.norm m.region m.origin (m.centers i),sc]
    intro mis
    have dp := (hp.trans_le (m.radii i)).trans mis
    linarith only [(le_div_iff₀ dp).mp (lo.trans (least i mis))]
  have ha' : 0 < R.R.A := by rw [row.ratio];exact one_div_pos.mpr (sub_pos.mpr hh)
  have lab := Chart.labels_A row.flags.1 row.flags.2.1 row.flags.2.2 ha' (ll.trans lh)
    row.safe.1 al ah ay bl bh by' (sup a ha) (sup b hb) one norm ref rat
  have loss := Chart.loss_regular (C:=C) row.flags.1 norm ref
  have bp := zero_lt_one.trans_le row.radius.1
  have sub := (closedBall_subset_closedBall (show C.ρ*R.B ≤ B by rwa [sc])).trans s.clearance.inner
  have origin : o ∈ interior (closedBall o (C.ρ*R.B)) :=
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self (mul_pos C.pos bp))
  rw [← sc]
  exact C.plan row.near row.far lab (cut_A row) loss (convex_closedBall _ _) origin sub
    (stations_inner bp.le row.sites) (fun X => C.pos.le.trans (one X)) E.lip E.low

#print axioms apply_A
end Piercing.Simplified

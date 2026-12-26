import RegionF
import ReferenceF
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w : Plane} {ρ B k : ℝ} {F : Plane → Plane}

theorem supports_F (s : Supported P c r o ρ B F u v w)
    (C : Chart) (e : C.e = midRay u v) (ek : k = gapK u v)
    (hk : 1/4 ≤ k) (kt : k < 1/3) :
    ∃ a ∈ activeSet P c r o ρ F, ∃ b ∈ activeSet P c r o ρ F,
      C.Xc a = -k ∧ C.Xc b = -k ∧ C.Yc a ≤ -0.9428 ∧ 0.9428 ≤ C.Yc b := by
  have D := s.minimum.directions s.radial
  have hu := D.units _ s.first
  have hv := D.units _ s.second
  obtain ⟨a,b⟩ := mid_dot hu hv (D.nonopp _ s.first _ s.second)
  have ex : C.Xc u = -k := by rw [Chart.Xc,e,ek,← a,neg_neg]
  have ey : C.Xc v = -k := by rw [Chart.Xc,e,ek,← b,neg_neg]
  have sum : C.Yc u+C.Yc v = 0 := by
    have h : det2 C.e (u+v) = 0 := by
      rw [e,det_flip,midRay]
      change -axis (u+v) _ = 0
      rw [map_smul,map_neg]
      change -(_ • (-det2 (u+v) (u+v))) = 0
      simp
    have d : det2 C.e (u+v) = det2 C.e u+det2 C.e v := by
      simp only [det2,PiLp.add_apply];ring
    unfold Chart.Yc
    rw [← mul_add,← d,h,mul_zero]
  have q := C.norm u
  rw [hu,ex] at q
  have t : 0.9428^2 ≤ C.Yc u^2 := by nlinarith
  rcases le_total (C.Yc u) 0 with l|l
  · exact ⟨u,s.first,v,s.second,ex,ey,by nlinarith,by nlinarith⟩
  exact ⟨v,s.second,u,s.first,ey,ex,by nlinarith,by nlinarith⟩

theorem apply_F [Finite ι] (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) (hk : 1/4 ≤ gapK u v) (kt : gapK u v < 1/3)
    (bd : ρ/gapK u v ≤ B) (safe : Triangle o (midRay u v) ρ (gapK u v) ⊆ P) :
    HasPlan P c r o ρ F := by
  have m := s.minimum
  have pos := m.positive
  have he := mid_unit ((m.directions s.radial).nonopp _ s.first _ s.second)
  obtain ⟨j,g,_,hg,_,_,vl,yl,virt⟩ := reference_F s fail rfl hk kt bd
  obtain ⟨σ,hσ,es⟩ : ∃ σ : ℝ, σ^2=1 ∧ σ*det2 (midRay u v) g = |det2 (midRay u v) g| := by
    rcases le_total (det2 (midRay u v) g) 0 with l|l
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos l,neg_one_mul]⟩
    exact ⟨1,by norm_num,by rw [abs_of_nonneg l,one_mul]⟩
  let C : Chart := ⟨midRay u v,he,σ,hσ,ρ,pos⟩
  obtain ⟨a,ha,b,hb,ax,bx,ay,by'⟩ := supports_F s C rfl rfl hk kt
  let _ : Nonempty ι := ⟨j⟩
  obtain ⟨f,E⟩ := envelope (fun i => F (c i)) r
  have one : ∀ X, C.ρ ≤ f X := E.constant m.radii
  have norm : ∀ X, ‖X‖-C.ρ ≤ f X := by
    have h (i : ι) : dist (F (c i)) 0 ≤ r i+ρ := by
      rw [dist_zero_right,s.radial.norm m.region m.origin (m.centers i),d_symm]
      linarith only [m.bound i]
    simpa only [dist_zero_right] using E.distance h
  have ref : ∀ X, dist X ((C.ρ*2.093) • g)-C.ρ*2.093 ≤ f X := by
    apply E.distance
    intro i
    change dist (F (c i)) ((ρ*2.093) • g) ≤ r i+ρ*2.093
    rw [mul_comm ρ]
    simpa using virt i
  have sup (x : Plane) (hx : x ∈ activeSet P c r o ρ F) :
      ∀ X, C.ρ-⟪x,X⟫ ≤ f X := by
    obtain ⟨i,hx⟩ := hx
    exact E.support hx.2.1 (m.support_bound s.radial hx.2.1 hx.2.2 hx.1)
  have yp : 0 ≤ C.Yc g := (abs_nonneg _).trans_eq es.symm
  have yh : C.Yc g < 0.292 := es.trans_lt yl
  have lab := Chart.labels_F hk kt ax bx ay by' (sup a ha) (sup b hb) one norm hg vl yp yh ref
  have loss := Chart.loss_F (C:=C) hg vl yp yh norm ref
  have sub := triangle_ball (o:=o) he pos hk kt
  have h : o ∈ interior (Triangle o (midRay u v) ρ (gapK u v)) :=
    interior_maximal (ball_subset_closedBall.trans sub) isOpen_ball
      (mem_ball_self (by positivity))
  refine C.plan edgesF raysF lab (Chart.cut_F hk kt) loss (triangle_convex _ _ _ _)
    h safe ?_ (fun X => pos.le.trans (one X)) E.lip E.low
  intro i
  apply sub
  apply stations_inner (C:=C) (R:=bookF) (by norm_num [bookF]) _ i
  intro j
  fin_cases j <;> norm_num [bookF]

#print axioms apply_F
end Piercing.Simplified

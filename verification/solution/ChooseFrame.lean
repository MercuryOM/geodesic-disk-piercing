import LocalFrame
import GapScalar
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
open Piercing.Right
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w : Plane} {ρ B : ℝ} {F : Plane → Plane}

theorem choose_frame (s : Supported P c r o ρ B F u v w)
    (kt : gapK u v < 1/3) (hb : B < 4*ρ) (hc : B < ρ/gapK u v) :
    ∃ m v' σ j, ((u = -m ∧ v = v') ∨ (u = v' ∧ v = -m)) ∧
      Frame P o m v' j σ B ρ (gapK u v) := by
  have M := s.minimum
  have hu := (M.directions s.radial).units _ s.first
  have hv := (M.directions s.radial).units _ s.second
  obtain ⟨kp,ip,det⟩ := gap_values hu hv s.surrounds.1 kt
  have bp := M.positive.trans s.clearance.strict
  obtain ⟨p,hp,eq⟩ := s.clearance.attained
  have hn := Ne.symm (dist_pos.mp (eq.symm ▸ bp : 0 < dist o p))
  let j := unitDir o p
  have hj : ‖j‖ = 1 := norm_unit hn
  have ep : o+B • j = p := by rw [← eq,show j = unitDir o p from rfl,dir_mul hn,add_sub_cancel]
  let W := fun a b : Plane => {z : Plane | z ∉ P ∧ B < dist o z ∧ dist o z < 4*ρ ∧
    ¬ InFan a b (z-o) ∧ ⟪z-o,a⟫ ≤ ⟪b,z-o⟫}
  have lim : o+B • j ∈ closure (W u v ∪ W v u) := by
    rw [ep]
    have c0 : p ∈ closure Pᶜ := by rw [closure_compl];exact hp.2
    have d0 : B < 2*ρ/‖u+v‖ := by
      rw [gapK,div_div_eq_mul_div] at hc
      rwa [mul_comm ρ] at hc
    have op : IsOpen (ball o (min (4*ρ) (2*ρ/‖u+v‖))) := isOpen_ball
    have p0 : p ∈ ball o (min (4*ρ) (2*ρ/‖u+v‖)) := by
      rw [mem_ball,dist_comm,eq];exact lt_min hb d0
    refine closure_mono ?_ (op.inter_closure ⟨p0,c0⟩)
    rintro z ⟨hz,out⟩
    rw [mem_ball,dist_comm,lt_min_iff] at hz
    have lo : B < dist o z := by
      by_contra! q
      exact out (s.clearance.inner (by rw [mem_closedBall,dist_comm];exact q))
    have ex : ¬ InFan u v (z-o) := by
      intro h
      apply out
      have f := (M.closed_fan s.radial s.first s.second s.surrounds.1).2 (z-o) h
        (by rw [← dist_eq_norm,dist_comm];exact hz.2.le)
      rwa [add_sub_cancel] at f
    rcases le_total ⟪z-o,u⟫ ⟪v,z-o⟫ with h|h
    · exact Or.inl ⟨out,lo,hz.1,ex,h⟩
    rw [real_inner_comm (z-o) v,real_inner_comm u (z-o)] at h
    exact Or.inr ⟨out,lo,hz.1,fun a => ex a.swap,h⟩
  rw [closure_union] at lim
  rcases lim with g|g
  · refine ⟨-u,v,1,j,Or.inl ⟨(neg_neg u).symm,rfl⟩,make_frame M.origin
      (by rw [norm_neg,hu]) hv hj (by norm_num) ?_ ?_ kp kt bp ?_⟩
    · rw [X,inner_neg_right,real_inner_comm,ip];ring
    · rw [Y,dnegL,one_mul,det]
    simpa only [X,inner_neg_right,neg_neg] using g
  refine ⟨-v,u,-1,j,Or.inr ⟨rfl,(neg_neg v).symm⟩,make_frame M.origin
    (by rw [norm_neg,hv]) hu hj (by norm_num) ?_ ?_ kp kt bp ?_⟩
  · rw [X,inner_neg_right,ip];ring
  · rw [Y,dnegL,det_flip v u,det];ring
  simpa only [X,inner_neg_right,neg_neg] using g

#print axioms choose_frame
end Piercing.Simplified

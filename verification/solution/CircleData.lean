import Rotate
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

structure Room where
  P : Set Plane
  o : Plane
  ρ : ℝ
  F : Plane → Plane
  hp : SimpleRegion P
  ho : o ∈ P
  pos : 0 < ρ
  radial : Radial P o F
  ball : Metric.closedBall o (4*ρ) ⊆ P

structure Target (A : Room) where
  c : Plane
  r : ℝ
  u : Plane
  z : ℝ
  mem : c ∈ A.P
  hr : 0 ≤ r
  hu : ‖u‖ = 1
  dir : A.F c = d A.P A.o c • u
  hz : 0 < z
  le : z ≤ 1
  exc : d A.P A.o c - r = z*A.ρ
  deep : min 4 (2.5*(1+z))*A.ρ ≤ d A.P A.o c

variable {A : Room} {C E : Target A} {p : Plane} {x b : ℝ}
def loc (A : Room) (p : Plane) := A.o + A.ρ • p
def Meets (C E : Target A) := d A.P C.c E.c ≤ C.r + E.r
def SignOK (ε : ℝ) := ε = 1 ∨ ε = -1

theorem Room.mem (A : Room) (h : ‖p‖ ≤ 4) : loc A p ∈ A.P := by
  apply A.ball
  rw [Metric.mem_closedBall,loc,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos A.pos]
  exact (mul_le_mul_of_nonneg_left h A.pos.le).trans_eq (mul_comm _ _)
theorem Room.inside (A : Room) (h : ‖p‖ < 4) : loc A p ∈ interior A.P := by
  apply (interior_maximal (Metric.ball_subset_closedBall.trans A.ball) Metric.isOpen_ball)
  rw [Metric.mem_ball,loc,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos A.pos]
  exact (mul_lt_mul_of_pos_left h A.pos).trans_eq (mul_comm _ _)
theorem loc_smul (A : Room) (b : ℝ) (u : Plane) : loc A (b • u) = A.o + (b*A.ρ) • u := by
  rw [loc,smul_smul,mul_comm]

theorem Meets.sweep (h : Meets C E) :
    ∃ f, Sweep A.P A.o C.c E.c C.u E.u C.r E.r A.F f := by
  obtain ⟨f,hf⟩ := exists_geodesic A.hp C.mem E.mem
  exact ⟨f,A.hp,A.ho,C.mem,E.mem,A.radial,hf,C.hu,E.hu,C.dir,E.dir,h,
    by rw [C.exc,E.exc]; exact add_pos (mul_pos C.hz A.pos) (mul_pos E.hz A.pos)⟩

theorem Meets.tip (h : Meets C E) :
    (C.z+E.z)*A.ρ ≤ d A.P A.o C.c * (1 + ⟪C.u,E.u⟫) := by
  have hh := A.radial.project A.hp A.ho E.mem C.mem E.hu E.dir
  rw [C.dir,real_inner_smul_right,real_inner_comm C.u E.u,d_symm A.P E.c] at hh
  unfold Meets at h
  linarith only [C.exc,E.exc,h,hh]

theorem Meets.cross (h : Meets C E) {e : Plane}
    (hn : det2 C.u E.u ≠ 0) (he : ‖e‖ = 1) (hf : InFan C.u E.u e) :
    ∃ q ∈ A.P, ∃ t : ℝ, 0 < t ∧ Visible A.P A.o q ∧ q-A.o = t • e ∧
      (C.z+E.z)*A.ρ ≤ t*⟪C.u+E.u,e⟫ ∧
      d A.P C.c q ≤ C.r - E.z*A.ρ + t*⟪E.u,e⟫ := by
  obtain ⟨f,H⟩ := h.sweep
  obtain ⟨q,hq,t,ht,hv,eq,hs⟩ := H.closed_crossing hn he hf
  have a := A.radial.project A.hp A.ho C.mem hq C.hu C.dir
  have b' := A.radial.project A.hp A.ho E.mem hq E.hu E.dir
  rw [A.radial.direct hq hv,eq,real_inner_smul_right] at a b'
  refine ⟨q,hq,t,ht,hv,eq,?_,?_⟩
  · rw [inner_add_left]
    linarith only [hs,a,b',C.exc,E.exc,H.meet]
  linarith only [hs,b',E.exc,H.meet]

end Piercing.Inside

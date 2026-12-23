import Rotate
import Numeric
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
  deep : 2.5*(1+z)*A.ρ ≤ d A.P A.o c

variable {A : Room} {C E : Target A} {p : Plane} {x b : ℝ}
def loc (A : Room) (p : Plane) := A.o + A.ρ • p
def site (A : Room) (u : Plane) (x : ℝ) := loc A ((2.5:ℝ) • rot u x)
def Hit (C : Target A) (x : ℝ) := site A C.u x ∈ geoDisk A.P C.c C.r
def Meets (C E : Target A) := d A.P C.c E.c ≤ C.r + E.r
def Both (C : Target A) (m : ℝ) := ∀ x : ℝ, |x| ≤ m → Hit C x
def SignOK (ε : ℝ) := ε = 1 ∨ ε = -1

theorem Room.mem (A : Room) (h : ‖p‖ ≤ 4) : loc A p ∈ A.P := by
  apply A.ball
  rw [Metric.mem_closedBall,loc,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos A.pos]
  exact (mul_le_mul_of_nonneg_left h A.pos.le).trans_eq (mul_comm _ _)
theorem site_mem (A : Room) {u : Plane} (hu : ‖u‖ = 1) (x : ℝ) : site A u x ∈ A.P := by
  unfold site
  apply A.mem
  rw [norm_smul,unit hu,Real.norm_eq_abs]
  norm_num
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

theorem Meets.force (h : Meets C E) (hn : det2 C.u E.u ≠ 0)
    (hf : InFan C.u E.u p) (he : ⟪C.u+E.u,p⟫ < C.z+E.z) : loc A p ∈ A.P := by
  by_cases hp : p = 0
  · simp [hp,loc,A.ho]
  let e := NormedSpace.normalize p
  have en : ‖e‖ = 1 := NormedSpace.norm_normalize hp
  have fan : InFan C.u E.u e := hf.smul (inv_nonneg.mpr (norm_nonneg _))
  obtain ⟨q,_,t,ht,hv,eq,hs,_⟩ := h.cross hn en fan
  have ee : ‖p‖ • e = p := NormedSpace.norm_smul_normalize _
  have hl : ‖p‖ * ⟪C.u+E.u,e⟫ < C.z+E.z := by rw [← real_inner_smul_right,ee]; exact he
  have hpos := pos_of_mul_pos_right ((mul_pos (add_pos C.hz E.hz) A.pos).trans_le hs) ht.le
  have le : A.ρ*‖p‖ ≤ t := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hs,mul_lt_mul_of_pos_left hl A.pos]
  have hi : A.ρ*‖p‖/t ∈ timeSet :=
    ⟨div_nonneg (mul_nonneg A.pos.le (norm_nonneg _)) ht.le,(div_le_one ht).mpr le⟩
  have hm := hv hi
  rwa [linePt,eq,smul_smul,div_mul_cancel₀ _ ht.ne',← smul_smul,ee] at hm

end Piercing.Inside


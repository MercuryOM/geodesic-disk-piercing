import Interior
import Narrow
open Set
open scoped RealInnerProductSpace
namespace Piercing
open Grid
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane}

def CapBounds (k ρ D U z : ℝ) :=
  (1/4 ≤ k → k ≤ 0.294 →
    D < 3.4*ρ ∧ 44/51 ≤ U ∧ (3.4*U-0.6)*D < 5.6*(ρ+z)) ∧
  (1 ≤ 16*k^2*(1-k^2) → D < ρ/k ∧ 2*k*U*D < ρ+z)

def BadDisk (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) (u v : Plane) :=
  ∃ (i : ι) (x : Plane) (l : ℝ), 0 < d P o (C i)-R i ∧ ‖x‖ = 1 ∧
    F (C i) = d P o (C i) • x ∧ InFan u v (-x) ∧
    Clip P o (midRay u v) (ρ/gapK u v) l ∧
    (1/7 ≤ gapK u v → l = ρ/gapK u v) ∧
    OffAxis P o (C i) x (midRay u v) (R i) ρ (gapK u v) l ∧
    CapBounds (gapK u v) ρ (d P o (C i)) ⟪x,midRay u v⟫ (d P o (C i)-R i)

theorem Supported.bad_disk (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (hk1 : gapK u v < 1/3) :
    BadDisk P C R o ρ F u v := by
  obtain ⟨i,x,l,hz,hx,ex,hf,cl,hl,off⟩ := s.witness fail hk1
  refine ⟨i,x,l,hz,hx,ex,hf,cl,hl,off,?_⟩
  have m := s.minimum
  have hp := m.positive
  have H := m.directions s.radial
  have hk := (gap_values (H.units _ s.first) (H.units _ s.second) s.surrounds.1 hk1).1
  have hu := mid_unit (H.nonopp _ s.first _ s.second)
  have hB := s.obstruction fail hk1
  have hb := (hp.trans s.clearance.strict).le
  have hz1 := m.bound i
  rw [d_symm] at hz1
  have h (lo : 1/4 ≤ gapK u v) : l*gapK u v = ρ := by
    rw [hl (by linarith),div_mul_cancel₀ _ hk.ne']
  constructor
  · intro lo hi
    exact off.narrow lo hi (h lo) hp hz hz1 s.radial m.region m.origin (m.centers i)
      ex hx hu s.clearance ((hB.caps hb lo hk1).2 hi) (m.radii i) cl.visible
  intro angle
  have lo : 1/4 ≤ gapK u v := by
    nlinarith only [angle,sq_nonneg ((gapK u v)^2),hk]
  have eq := hl (by linarith)
  have H' := off.wide lo hk1 (h lo) hp hz hz1 s.radial m.region m.origin (m.centers i)
    ex hx hu s.clearance (eq.trans_le (hB.wide hk hk1 angle)) (hp.le.trans (m.radii i))
  rwa [eq] at H'

structure Hard (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ B : ℝ) (F : Plane → Plane) (u v w : Plane) (j : ι) (x : Plane) : Prop where
  supported : Supported P C R o ρ B F u v w
  ref : Reference P C R o ρ F j x
  close : B < 4*ρ
  small : gapK u v < 1/3
  off_table : ¬ InTable ρ B (hstar P o (C j) (R j) ρ)
  failed : ¬ GapPoint P C R o F u v
  tests : Obstruction (gapK u v) ρ B
  disk : BadDisk P C R o ρ F u v

theorem Hard.ratios (h : Hard P C R o ρ B F u v w j x) (lo : 1/4 ≤ gapK u v) :
    0.205 < hstar P o (C j) (R j) ρ ∧
    (gapK u v ≤ 0.294 → 0.30 < hstar P o (C j) (R j) ρ) := by
  have s := h.supported
  have H := h.tests.caps (s.minimum.positive.trans s.clearance.strict).le lo h.small
  constructor
  · by_contra! hn
    exact h.off_table (.inr (.inr (.inl ⟨H.1,hn⟩)))
  intro k
  by_contra! hn
  exact h.off_table (.inr (.inr (.inr (.inr (.inl ⟨H.2 k,hn⟩)))))

def HardOpen : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {C : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane},
    Hard P C R o ρ B F u v w j x → Pierces (fun i => geoDisk P (C i) (R i)) P 4

theorem exact_iff_hard : ExactFour ↔ HardOpen := by
  constructor
  · intro h ι _ P C R o ρ B F u v w j x inst
    exact (exact_iff_supported.mp h) inst.supported
  intro h
  apply exact_iff_gap.mpr
  intro ι _ P C R o ρ B F u v w j x s ref close small table
  by_cases fail : GapPoint P C R o F u v
  · exact .inl fail
  exact .inr (h (j := j) (x := x) (w := w) (u := u) (v := v) (F := F) (ρ := ρ) (B := B)
    (o := o) (C := C) (R := R) ⟨s,ref,close,small,table,fail,
      s.obstruction fail small,s.bad_disk fail small⟩)

#print axioms Supported.bad_disk
#print axioms Hard.ratios
#print axioms exact_iff_hard
end Piercing

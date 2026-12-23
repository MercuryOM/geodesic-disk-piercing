import LowAxes
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Low
open Grid (base base_pos)
open Long (Gate edge)
open Fix (X Y)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H σ q : ℝ} {F : Plane → Plane} {u v w a z x e n : Plane} {i j l : ι} {r : Row}

structure Config (r : Row) (H : ℝ) : Prop where
  hl : 0 ≤ H
  hh : H ≤ 1/2
  eq : (r.H:ℝ) = M*H
  tl : 0 ≤ (r.T:ℝ)
  th : (r.T:ℝ) ≤ M*Real.sqrt (1-H^2)
  wall : (r.W:ℝ) ≤ M*Long.edge H
  ap : 0 < (r.A:ℝ)
  virt : M^2 ≤ (r.A:ℝ)*(M-r.H)
  l0 : 0 ≤ (r.L:ℝ)
  l1 : (r.L:ℝ) ≤ M
  rad : 2*M ≤ (1-H)*r.rad

theorem frame (ha : ‖a‖ = 1) (hs : |σ| = 1) (z b : Plane) :
    M*⟪z,b⟫ = X a z*⟪b,a⟫+Y a σ z*(σ*det2 a b) := by
  have e : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  rw [X,Y,dot_frame z b ha]
  linear_combination -M*det2 a z*det2 a b*e

theorem slopes (s : Supported P C R o ρ B F u v w)
    (ha : ‖a‖ = 1) (hs : |σ| = 1) (hq : 0 < q) (eq : q*ρ = M)
    (cfg : Config r H) (ori : Oriented P C R o ρ F a σ H) (img : F (C l) = d P o (C l) • z) :
    (0 ≤ X a z → 0 ≤ Y a σ z →
      M^3+(r.T:ℝ)*|Y a σ z| * (q*d P o (C l)) ≤ M^2*(q*R l)) ∧
    (X a z ≤ 0 → Y a σ z ≤ 0 →
      M^3+(r.T:ℝ)*|Y a σ z| * (q*d P o (C l)) ≤ M^2*(q*R l) ∨
      M^2+(0.991*|Y a σ z|+0.13*X a z)*(q*d P o (C l)) ≤ M*(q*R l)) := by
  obtain ⟨b,hb,c,hc,bc,cc,bd,cd,c'⟩ := ori
  have dp := mul_pos base_pos hq
  have g := mul_nonneg hq.le (d_nonneg P o (C l))
  have proj {p : Plane} (hp : p ∈ activeSet P C R o ρ F) :
      M^2-(M*⟪z,p⟫)*(q*d P o (C l)) ≤ M*(q*R l) := by
    linarith only [mul_le_mul_of_nonneg_left (s.projected hp img) dp.le,
      congrArg (fun y => M*y) eq]
  have full {p : Plane} (hp : p ∈ activeSet P C R o ρ F)
      (h : M*⟪z,p⟫ ≤ -(|Y a σ z| * Real.sqrt (1-H^2))) :
      M^3+(r.T:ℝ)*|Y a σ z| * (q*d P o (C l)) ≤ M^2*(q*R l) := by
    have bound : (r.T:ℝ)*|Y a σ z| ≤ -(M*(M*⟪z,p⟫)) := by
      linarith only [mul_le_mul_of_nonneg_left h base_pos.le,
        mul_le_mul_of_nonneg_right cfg.th (abs_nonneg (Y a σ z))]
    linarith only [mul_le_mul_of_nonneg_right bound g,mul_le_mul_of_nonneg_left (proj hp) base_pos.le]
  constructor
  · intro hx hy
    apply full hb
    rw [frame ha hs,abs_of_nonneg hy]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hx bc,mul_le_mul_of_nonneg_left bd hy]
  intro hx hy
  rcases le_total 0 ⟪c,a⟫ with h|h
  · left
    apply full hc
    rw [frame ha hs,abs_of_nonpos hy]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hx h,mul_le_mul_of_nonpos_left cd hy]
  right
  have t : 0.991*|Y a σ z|+0.13*X a z ≤ -(M*⟪z,c⟫) := by
    rw [frame ha hs,abs_of_nonpos hy]
    linarith only [mul_le_mul_of_nonpos_left cc hx,mul_le_mul_of_nonpos_left (c' h) hy]
  linarith only [mul_le_mul_of_nonneg_right t g,proj hc]

#print axioms slopes
end Piercing.Low


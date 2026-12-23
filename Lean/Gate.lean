import WallCase
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Long
variable {P : Set Plane} {o u v x n y z : Plane} {ρ B H R : ℝ}

def edge (H : ℝ) := (Real.sqrt (1-H^2)-Real.sqrt 3*H)/2

def Gate (x n : Plane) (H B R : ℝ) : Set Plane :=
  {p | ‖p‖ ≤ R ∧ ∀ w : Plane, ‖w‖ = 1 → -H ≤ ⟪x,w⟫ → edge H ≤ ⟪n,w⟫ → ⟪w,p⟫ ≤ B}

theorem gate_convex (x n : Plane) (H B R : ℝ) : Convex ℝ (Gate x n H B R) := by
  rintro p ⟨hp,p1⟩ q ⟨hq,q1⟩ a b ha hb e
  have l : p ∈ Metric.closedBall (0:Plane) R := by simpa using hp
  have r : q ∈ Metric.closedBall (0:Plane) R := by simpa using hq
  refine ⟨by simpa using (convex_closedBall (0:Plane) R) l r ha hb e,?_⟩
  intro w hw h1 h2
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (p1 w hw h1 h2) ha,
    mul_le_mul_of_nonneg_left (q1 w hw h1 h2) hb,congrArg (fun z => z*B) e]

theorem edge_nonneg (hl : 0 ≤ H) (hh : H ≤ 1/2) : 0 ≤ edge H := by
  have h : Real.sqrt 3*H ≤ Real.sqrt (1-H^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by nlinarith),mul_pow,Real.sq_sqrt (by norm_num)]
    nlinarith
  unfold edge;linarith

theorem edge_le (hl : 0 ≤ H) : edge H ≤ Real.sqrt (1-H^2) := by
  unfold edge
  linarith only [Real.sqrt_nonneg (1-H^2),mul_nonneg (Real.sqrt_nonneg 3) hl]

theorem dot_cap (hn : ‖n‖ = 1) (hu : ‖u‖ = 1) (hy : ‖y‖ = 1)
    (h1 : Real.sqrt (1-H^2) ≤ -⟪n,u⟫) (h2 : 1/2 ≤ -⟪y,u⟫)
    (hl : 0 ≤ H) (hh : H ≤ 1/2) : edge H ≤ ⟪n,y⟫ := by
  have a := unit_lagrange hn hu
  have b := unit_lagrange hy hu
  have c : |det2 u n| ≤ H := by
    apply le_of_sq_le_sq _ hl
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by nlinarith only [hl,hh]),neg_sq] at h3
    rw [sq_abs];linarith only [a,h3]
  have d : |det2 u y| ≤ Real.sqrt 3/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,div_pow,Real.sq_sqrt (by norm_num)]
    nlinarith only [b,h2]
  have e := mul_le_mul c d (abs_nonneg _) hl
  rw [← abs_mul] at e
  rw [dot_frame n y hu,edge]
  linarith only [(abs_le.mp e).1,mul_le_mul h2 h1 (Real.sqrt_nonneg _) (by linarith only [h2])]

theorem high_on_fan (h1 : edge H ≤ ⟪n,v⟫) (h2 : edge H ≤ ⟪n,y⟫)
    (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hf : InFan v y z) (hl : 0 ≤ H) (hh : H ≤ 1/2) : edge H ≤ ⟪n,z⟫ := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hf
  have g := norm_add_le (a • v) (b • y)
  rw [hz,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
    abs_of_nonneg hb,hv,hy] at g
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left h1 ha,mul_le_mul_of_nonneg_left h2 hb,
    mul_le_mul_of_nonneg_left g (edge_nonneg hl hh)]

theorem forward (hv : ‖v‖ = 1) (hz : ‖z‖ = 1) (a : |⟪x,v⟫| ≤ H)
    (h : 0 ≤ det2 v x*det2 v z) : -H ≤ ⟪x,z⟫ := by
  have p := abs_real_inner_le_norm z v
  rw [hz,hv,mul_one] at p
  have b := mul_le_mul a p (abs_nonneg _) ((abs_nonneg _).trans a)
  rw [← abs_mul,mul_one] at b
  rw [dot_frame x z hv]
  linarith only [(abs_le.mp b).1,h]

end Piercing.Long

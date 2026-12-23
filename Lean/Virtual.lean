import Foundation
open scoped RealInnerProductSpace
namespace Piercing

def Virtual {ι : Type} (c : ι → Plane) (R : ι → ℝ) (F : Plane → Plane) (v : Plane) (A Z : ℝ) :=
  ∀ i, dist (F (c i)) (A • v) ≤ R i + A - Z

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ Z A B : ℝ} {F : Plane → Plane} {i j : ι} {v : Plane}

theorem Virtual.enlarge (h : Virtual c R F v B Z) (hv : ‖v‖ = 1) (he : B ≤ A) :
    Virtual c R F v A Z := by
  intro i
  have e : dist (B • v) (A • v) = A-B := by
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr he)]
  linarith only [h i,dist_triangle (F (c i)) (B • v) (A • v),e]

theorem Minimum.image_pair (m : Minimum P c R o ρ) (hF : Radial P o F) (i j : ι) :
    dist (F (c i)) (F (c j)) ≤ R i + R j :=
  (hF.nonexpansive m.region m.origin (m.centers i) (m.centers j)).trans (m.pairs i j)

theorem Minimum.virtual_direct (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hv : ‖v‖ = 1) (hj : F (c j) = d P o (c j) • v)
    (he : d P o (c j) ≤ A) (hz : Z ≤ d P o (c j) - R j) : Virtual c R F v A Z := by
  apply Virtual.enlarge _ hv he
  intro i
  rw [← hj]
  linarith only [m.image_pair hF i j,hz]

theorem radial_mix (x y : Plane) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    dist x (t • y) ≤ t * dist x y + (1-t) * ‖x‖ := by
  have e : x - t • y = t • (x-y) + (1-t) • x := by module
  rw [dist_eq_norm,e,dist_eq_norm]
  have h := norm_add_le (t • (x-y)) ((1-t) • x)
  rwa [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
    abs_of_nonneg (sub_nonneg.mpr hu)] at h

/-- Scale the projected reference by ρ/(ρ+z). The interpolation loss for
    any target is at most (1-t)ρ, which equals the gain t*z. -/
theorem Minimum.virtual_scaled (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hv : ‖v‖ = 1) (hj : F (c j) = d P o (c j) • v) {z : ℝ}
    (hz : z = d P o (c j) - R j) (hp : 0 ≤ z)
    (he : ρ * d P o (c j) / (ρ+z) ≤ A) : Virtual c R F v A 0 := by
  let t := ρ / (ρ+z)
  have h0 := m.positive
  have hd : 0 < ρ+z := by linarith
  have ht : 0 ≤ t := div_nonneg h0.le hd.le
  have hu : t ≤ 1 := (div_le_one hd).mpr (by linarith)
  have ht' : (1-t)*ρ = t*z := by
    have h : t*(ρ+z) = ρ := div_mul_cancel₀ _ hd.ne'
    linarith
  have he' : t*d P o (c j) ≤ A := by unfold t; rwa [div_mul_eq_mul_div]
  apply Virtual.enlarge _ hv he'
  intro i
  rw [← smul_smul,← hj]
  have h := radial_mix (F (c i)) (F (c j)) t ht hu
  rw [hF.norm m.region m.origin (m.centers i)] at h
  have hb := m.bound i
  rw [d_symm] at hb
  linarith only [h,mul_le_mul_of_nonneg_left (m.image_pair hF i j) ht,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu),ht',congrArg (fun w => t*w) hz]

/-- Both bounds in (4), including radial centers with zero projection. -/
theorem Virtual.radius4 (h : Virtual c R F v A Z) (m : Minimum P c R o ρ)
    {u : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hi : F (c i) = d P o (c i) • u) :
    max 0 (Real.sqrt ((d P o (c i))^2 - 2*A*⟪u,v⟫*d P o (c i) + A^2) - A + Z) ≤ R i ∧
    d P o (c i) - R i ≤ A * (1+⟪u,v⟫) - Z := by
  let x := d P o (c i)
  have he : ‖x • u - A • v‖^2 = x^2 - 2*A*⟪u,v⟫*x + A^2 := by
    rw [norm_sub_sq_real,norm_smul,norm_smul,hu,hv,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
    ring
  have hd : ‖x • u - A • v‖ ≤ R i + A - Z := by
    have h' := h i
    rwa [hi,dist_eq_norm] at h'
  have hl := real_inner_le_norm u (x • u - A • v)
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,one_pow,mul_one,one_mul] at hl
  constructor
  · apply max_le (m.positive.le.trans (m.radii i))
    change Real.sqrt (x^2 - 2*A*⟪u,v⟫*x + A^2) - A + Z ≤ _
    rw [← he,Real.sqrt_sq (norm_nonneg _)]
    linarith only [hd]
  change x - _ ≤ _
  linarith only [hd,hl]

#print axioms Minimum.virtual_direct
#print axioms Minimum.virtual_scaled
#print axioms Virtual.radius4
end Piercing

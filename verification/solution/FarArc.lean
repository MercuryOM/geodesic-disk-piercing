import Scalar
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {s c m d w L a b x y z A B : ℝ}

def Test (x s L d : ℝ) := 2*(x-s) ≥ L*(d-s^2)

theorem test_chord {u p : Plane} (hu : ‖u‖ = 1) (hB : 0 < B) (hs : s ≤ B)
    (h : Test ⟪p,u⟫ s (1/B) (‖p‖^2)) : dist (B • u) p ≤ B-s := by
  unfold Test at h
  change 1/B*(‖p‖^2-s^2) ≤ 2*(⟪p,u⟫-s) at h
  rw [one_div,inv_mul_le_iff₀ hB] at h
  apply le_of_sq_le_sq _ (sub_nonneg.mpr hs)
  rw [dist_eq_norm,norm_sub_sq_real,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left,real_inner_comm p u]
  linarith only [h]

#print axioms test_chord
end Piercing.Simplified

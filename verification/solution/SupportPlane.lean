import Foundation
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {u v w n : Plane}

theorem Surround.negative (h : Surround u v w) (hn : n ≠ 0) :
    ⟪n,u⟫ < 0 ∨ ⟪n,v⟫ < 0 ∨ ⟪n,w⟫ < 0 := by
  by_contra! h0
  have nonneg {p q : Plane} (a : 0 ≤ ⟪n,p⟫) (b : 0 ≤ ⟪n,q⟫) (f : InFan p q (-n)) :
      False := by
    obtain ⟨i,j,hi,hj,e⟩ := f
    have he := congrArg (fun x : Plane => ⟪n,x⟫) e

    rw [inner_neg_right,real_inner_self_eq_norm_sq,inner_add_right,
      real_inner_smul_right,real_inner_smul_right] at he
    linarith only [he,mul_nonneg hi a,mul_nonneg hj b,sq_pos_of_pos (norm_pos_iff.mpr hn)]
  rcases h.cover (-n) with f|f|f
  · exact nonneg h0.1 h0.2.1 f
  · exact nonneg h0.2.1 h0.2.2 f
  exact nonneg h0.2.2 h0.1 f

theorem dot_xy (x y : Plane) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,Fin.sum_univ_two,mul_comm]

theorem unit_lagrange (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (det2 v u)^2 + ⟪u,v⟫^2 = 1 := by
  have e : (det2 v u)^2 + ⟪u,v⟫^2 = ⟪u,u⟫ * ⟪v,v⟫ := by
    simp only [det2,dot_xy]
    ring
  rw [e,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hu,hv]
  norm_num

theorem perpendicular_sq (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (⟪u-⟪u,v⟫ • v,w⟫)^2 = (1-⟪u,v⟫^2)*(1-⟪v,w⟫^2) := by
  have e : ⟪u-⟪u,v⟫ • v,w⟫ = det2 v u * det2 v w := by
    rw [inner_sub_left,real_inner_smul_left]
    have z : ⟪v,v⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hv];norm_num
    have id : ⟪u,w⟫ * ⟪v,v⟫ - ⟪u,v⟫ * ⟪v,w⟫ = det2 v u * det2 v w := by
      simp only [det2,dot_xy]
      ring
    rwa [z,mul_one] at id
  have a := unit_lagrange hu hv
  have b := unit_lagrange hw hv
  rw [real_inner_comm v w] at b
  rw [e,mul_pow,← eq_sub_of_add_eq a,← eq_sub_of_add_eq b]

/-- The support selected against S*T*v + H*(u-D*v) has horizontal
    coordinate in [-H,H] and vertical coordinate at most -S*T. -/
theorem cap_scalar {x y H S T : ℝ} (hH : 0 ≤ H) (hS : 0 < S) (hT : 0 < T)
    (ht : T^2 = 1-H^2) (hy : y^2 = S^2*(1-x^2))
    (hx : -H ≤ x) (h : S*T*x + H*y < 0) :
    |x| ≤ H ∧ y ≤ -(S*T) := by
  have q : 0 < S*T := mul_pos hS hT
  have e : y^2 - (S*T)^2 = S^2*(H^2-x^2) := by rw [hy,mul_pow,ht]; ring
  have hx' : x < H := by
    by_contra! hn
    have le := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg S)
      (show H^2-x^2 ≤ 0 by nlinarith)
    have lt : -(S*T) ≤ y := by nlinarith only [le,e,q]
    linarith only [h,mul_le_mul_of_nonneg_left hn q.le,mul_le_mul_of_nonneg_left lt hH]
  have he := mul_nonneg (sq_nonneg S) (show 0 ≤ H^2-x^2 by nlinarith)
  have hh : y < S*T := by
    by_contra! hn
    linarith only [h,mul_le_mul_of_nonneg_left hx q.le,mul_le_mul_of_nonneg_left hn hH]
  exact ⟨abs_le.mpr ⟨hx,hx'.le⟩,by nlinarith only [e,he,hh,q]⟩

#print axioms Surround.negative
#print axioms perpendicular_sq
#print axioms cap_scalar
end Piercing


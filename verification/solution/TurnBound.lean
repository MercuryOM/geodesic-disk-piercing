import FanChoice
import SupportPlane
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o u v e j f : Plane} {ρ c L D : ℝ}

def CutRay (P : Set Plane) (o j : Plane) (D : ℝ) : Prop :=
  ∀ l : ℝ, 0 < l → Visible P o (o+l • j) → l ≤ D

theorem dot_frame (u v : Plane) (he : ‖e‖ = 1) :
    ⟪u,v⟫ = ⟪u,e⟫*⟪v,e⟫ + det2 e u * det2 e v := by
  have h : ⟪u,v⟫ * ⟪e,e⟫ = ⟪u,e⟫*⟪v,e⟫ + det2 e u * det2 e v := by
    simp only [det2,dot_xy];ring
  simpa only [real_inner_self_eq_norm_sq,he,one_pow,mul_one] using h

theorem turn_bound (he : ‖e‖ = 1) (hj : ‖j‖ = 1)
    (a : det2 e v * det2 e j < 0) (b : 0 ≤ det2 j v * det2 j e) :
    ⟪v,j⟫ ≤ ⟪v,e⟫ := by
  have h1 := dot_frame v j he
  have h2 := dot_frame v e hj
  rw [real_inner_comm j e] at h2
  have h3 := real_inner_le_norm (-j) e
  rw [norm_neg,hj,he,inner_neg_left] at h3
  by_contra! hn
  linarith only [h1,h2,a,b,mul_nonneg (sub_nonneg.mpr hn.le)
    (show 0 ≤ 1+⟪j,e⟫ by linarith)]

end Piercing

import Basis
open scoped RealInnerProductSpace
namespace Piercing
variable {u v : Plane}
theorem gap_values (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : 0 < det2 u v)
    (hk1 : gapK u v < 1/3) :
    0 < gapK u v ∧ ⟪u,v⟫ = 2*(gapK u v)^2-1 ∧
    det2 u v = 2*gapK u v*Real.sqrt (1-(gapK u v)^2) := by
  have dot : ⟪u,v⟫ = 2*(gapK u v)^2-1 := by
    have h := norm_add_sq_real u v
    rw [hu,hv] at h
    unfold gapK
    linarith only [h]
  have h := unit_lagrange hu hv
  rw [det_flip,neg_sq,dot] at h
  have hk : 0 < gapK u v := by
    have hn : 0 ≤ gapK u v := by unfold gapK;positivity
    refine hn.lt_of_ne ?_
    intro he
    rw [← he] at h
    nlinarith only [h,hd]
  refine ⟨hk,dot,?_⟩
  have hsq := Real.sq_sqrt (show 0 ≤ 1-(gapK u v)^2 by nlinarith only [hk,hk1])
  apply (sq_eq_sq₀ hd.le (by positivity)).mp
  rw [mul_pow,hsq]
  linarith only [h]
end Piercing

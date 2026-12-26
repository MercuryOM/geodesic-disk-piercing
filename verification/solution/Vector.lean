import RightLarge
import Axes
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}

theorem vector (hm : ‖m‖ = 1) (sg : |σ| = 1) (eq : c^2+U^2 = 1) :
    ∃ e, ‖e‖ = 1 ∧ X m e = c ∧ Y m σ e = U := by
  have sq : σ^2 = 1 := by rw [← sq_abs,sg,one_pow]
  refine ⟨Cap.vec m c (σ*U),Cap.unit hm (by rw [mul_pow,sq,one_mul];exact eq),?_,?_⟩
  · rw [X,Cap.vec,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hm,real_inner_comm m (Basis.turn m),Basis.dot_turn,det_same];ring
  rw [Y,Cap.vec,det_mix,det_same,← Basis.dot_turn,real_inner_self_eq_norm_sq,Basis.norm_turn,hm]
  linear_combination U*sq

end Piercing.Right

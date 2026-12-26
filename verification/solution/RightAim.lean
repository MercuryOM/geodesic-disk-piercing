import Domain
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
variable {R C S x y c f h k X Y A D a b z d s : ℝ}

def Aim (R C S x y : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ D ≤ R ∧ D*(1-C) ≤ 2 ∧
    (∀ a b : ℝ, a^2+b^2 = 1 → 0 ≤ b → 0 ≤ a → 1 ≤ x*a+y*b+D*(1-(a*C+b*S))) ∧
    (∀ a b : ℝ, a^2+b^2 = 1 → 0 ≤ b → x*a+y*b < 1 →
      R*(a*C+b*S-C) ≤ 1+x*a+y*b)

theorem scalar (p : a^2+b^2 = 1) (q : C^2+S^2 = 1) : a*C+b*S ≤ 1 := by
  linarith only [p,q,sq_nonneg (a-C),sq_nonneg (b-S)]

theorem circle (p : a^2+b^2 = 1) (q : C^2+S^2 = 1)
    (dp : 1 ≤ D) (g : x^2+y^2-1 ≤ 2*D*(x*C+y*S-1)) :
    D*(a*C+b*S)-(x*a+y*b) ≤ D-1 := by
  apply le_of_sq_le_sq _ (sub_nonneg.mpr dp)
  have h : (D*C-x)^2+(D*S-y)^2 ≤ (D-1)^2 := by
    linarith only [g,congrArg (fun z => D^2*z) q]
  linarith only [h,sq_nonneg ((D*C-x)*b-(D*S-y)*a),
    congrArg (fun z => ((D*C-x)^2+(D*S-y)^2)*z) p]

end Piercing.Right

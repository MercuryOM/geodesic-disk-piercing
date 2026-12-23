import PruneLeft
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

theorem ordinary (w : Strip.Point R C S x y) (q : C^2+S^2 = 1)
    (rp : 1 ≤ R) (cp : 0 ≤ C) (h : R*(1-C) < 1.8) (low : x < 1) : Aim R C S x y := by
  have rr : 0 ≤ R := by linarith
  refine ⟨R,rr,le_rfl,by linarith only [h],?_⟩
  rcases w.right with r|⟨p,r⟩|r
  · exact (low.not_ge r).elim
  · constructor
    · intro a b n pb pa
      have l : a ≤ 1 := by nlinarith only [n,sq_nonneg b]
      have t : R*C-x ≤ R-1 := by linarith only [r]
      linarith only [mul_le_mul t l pa (sub_nonneg.mpr rp),mul_le_mul_of_nonneg_right p pb]
    intro a b n pb _
    have l : a ≤ 1 := by nlinarith only [n,sq_nonneg b]
    have la : -1 ≤ a := by nlinarith only [n,sq_nonneg b]
    linarith only [mul_le_mul_of_nonneg_right l (mul_nonneg rr cp),
      mul_le_mul_of_nonneg_right la w.x0,low,mul_le_mul_of_nonneg_right p pb]
  exact ⟨fun _ _ p _ _ => by linarith only [circle p q rp r],
    fun _ _ p _ _ => by linarith only [circle p q rp r,h]⟩

theorem vertical (w : Strip.Upright R C S s) (q : C^2+S^2 = 1)
    (rp : 1 ≤ R) (cp : 0 ≤ C) (h : 1.8 ≤ R*(1-C)) : Aim R C S 0 s := by
  have c1 : 0 < 1-C := pos_of_mul_pos_right (by linarith only [h] : 0 < R*(1-C))
    (by linarith only [rp])
  let D := 1.8/(1-C)
  have dp : 1 ≤ D := (le_div_iff₀ c1).mpr (by linarith only [cp])
  have dr : D ≤ R := (div_le_iff₀ c1).mpr h
  have eq : D*(1-C) = 1.8 := div_mul_cancel₀ _ c1.ne'
  refine ⟨D,by linarith,dr,by linarith only [eq],?_,?_⟩
  · intro a b p _ _
    have lens : (0:ℝ)^2+s^2-1 ≤ 2*D*(0*C+s*S-1) := by
      apply le_of_mul_le_mul_right _ c1
      linarith only [w.lens,congrArg (fun v => v*(s*S-1)) eq]
    linarith only [circle p q dp lens]
  intro a b p pb g
  have l : a ≤ 1 := by nlinarith only [p,sq_nonneg b]
  have u : S ≤ 1 := by nlinarith only [q,sq_nonneg C]
  have m : a*C+b*S-C ≤ b := by
    linarith only [mul_le_mul_of_nonneg_right l cp,mul_le_mul_of_nonneg_left u pb]
  linarith only [mul_le_mul_of_nonneg_left m (show 0 ≤ R by linarith only [rp]),
    mul_le_mul_of_nonneg_right w.range.2.2.2 pb,g]

#print axioms ordinary
#print axioms vertical
end Piercing.Right

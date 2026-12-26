import ArcSeam
open Set
noncomputable section
namespace Piercing.Simplified.Arc
variable {a b t x y A B u v r w d : ℝ}

def root (x : ℝ) := Real.sqrt x
theorem root_sq (h : 0 ≤ x) : root x^2 = x := Real.sq_sqrt h
theorem root_pos (x : ℝ) : 0 ≤ root x := Real.sqrt_nonneg _
theorem root_le (h : 0 ≤ y) (e : x ≤ y^2) : root x ≤ y := Real.sqrt_le_iff.mpr ⟨h,e⟩
theorem below_X (ha : 0 ≤ a) (ht : a ≤ t) (hw : t ≤ b)
    (hh : x < 1) (eq : 1/(1-x)+ -(1/(1-x))*X b+0*Y b = 1) :
    -X t ≤ -x := by
  have ex : X b = x := by
    have nz : 1-x ≠ 0 := by linarith
    field_simp at eq
    linarith
  linarith only [ex,x_dec (ha.trans ht) hw]
end Piercing.Simplified.Arc

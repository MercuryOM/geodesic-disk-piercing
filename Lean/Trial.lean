import Domain
namespace Piercing
theorem sq_bound (x y r : ℝ) (h : x^2 + y^2 ≤ r^2) (hr : 0 ≤ r) : -r ≤ x ∧ x ≤ r := by
  constructor <;> nlinarith [sq_nonneg y]
#print axioms sq_bound
end Piercing


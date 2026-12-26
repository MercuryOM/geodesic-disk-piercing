import Domain
namespace Piercing
theorem small_crossing (t s h a r c : ℝ) (hc : c ≤ r-a-h*t) (miss : r < c+(s-t)) : (1+h)*t < s-a := by linarith
#print axioms small_crossing

theorem large_crossing (z a s t h : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ha : z ≤ a) (hz : z ≤ s*h) (hp : 0 ≤ z) : z*(t/s-1) ≤ a+h*t := by
  field_simp
  nlinarith
#print axioms large_crossing
end Piercing


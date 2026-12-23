import Trial
namespace Piercing

theorem power_bound (x y a b r : ℝ) (h : (x-a)^2+(y-b)^2 ≤ r^2) : x^2+y^2-2*x*a-2*y*b+(a^2+b^2-r^2) ≤ 0 := by
  calc
    x ^ 2 + y ^ 2 - 2 * x * a - 2 * y * b + (a ^ 2 + b ^ 2 - r ^ 2)
      = (x - a) ^ 2 + (y - b) ^ 2 - r ^ 2 := by ring
    _ ≤ 0 := by linarith
#print axioms power_bound

theorem strict_power (x y w a b c : ℝ) (hw : 0 ≤ w) (hc : a^2+b^2 < w*c) (h : w*(x^2+y^2)-2*x*a-2*y*b+c ≤ 0) : False := by nlinarith [sq_nonneg (w * x - a), sq_nonneg (w * y - b), mul_nonpos_of_nonneg_of_nonpos hw h]
#print axioms strict_power

theorem box_bound (x a r M : ℝ) (h : -r ≤ x-a ∧ x-a ≤ r) (lo : -M ≤ a-r) (hi : a+r ≤ M) : -M ≤ x ∧ x ≤ M := by
  obtain ⟨h1, h2⟩ := h
  constructor <;> linarith
#print axioms box_bound

theorem ratio_bounds (r s : ℝ) (hr : 0 < r) (hs : 0 < s) : 0 ≤ r/(r+s) ∧ r/(r+s) ≤ 1 := by
  have h : 0 < r + s := by linarith
  constructor
  · positivity
  · rw [div_le_one h]
    linarith
#print axioms ratio_bounds

theorem ratio_left (r s d : ℝ) (hr : 0 < r) (hs : 0 < s) (hd : d ≤ r+s) : r/(r+s)*d ≤ r := by
  have h : 0 < r + s := by linarith
  calc
    r / (r + s) * d ≤ r / (r + s) * (r + s) :=
      mul_le_mul_of_nonneg_left hd (div_nonneg hr.le h.le)
    _ = r := div_mul_cancel₀ r h.ne'
#print axioms ratio_left

theorem ratio_right (r s d : ℝ) (hr : 0 < r) (hs : 0 < s) (hd : d ≤ r+s) : (1-r/(r+s))*d ≤ s := by
  have h : 0 < r + s := by linarith
  have h1 : 1 - r / (r + s) = s / (r + s) := by
    field_simp [h.ne']
    ring
  rw [h1]
  calc
    s / (r + s) * d ≤ s / (r + s) * (r + s) := by gcongr
    _ = s := by field_simp [h.ne']
#print axioms ratio_right

theorem box_mix (a b t M : ℝ) (ha : -M ≤ a ∧ a ≤ M) (hb : -M ≤ b ∧ b ≤ M) (ht : 0 ≤ t) (hu : t ≤ 1) : -M ≤ a+t*(b-a) ∧ a+t*(b-a) ≤ M := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ a + M by linarith [ha.1]),
               mul_nonneg ht (show 0 ≤ b + M by linarith [hb.1])]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.2),
               mul_nonneg ht (sub_nonneg.mpr hb.2)]
#print axioms box_mix

theorem crossing_sum (d e r s z a u v c f : ℝ) (hz : z = d-r) (ha : a = e-s) (hp : d-u ≤ c) (hq : e+v ≤ f) (h : c+f ≤ r+s) : z+a ≤ u-v := by linarith
#print axioms crossing_sum

theorem small_crossing (t s h a r c : ℝ) (hc : c ≤ r-a-h*t) (miss : r < c+(s-t)) : (1+h)*t < s-a := by linarith
#print axioms small_crossing

theorem large_crossing (z a s t h : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ha : z ≤ a) (hz : z ≤ s*h) (hp : 0 ≤ z) : z*(t/s-1) ≤ a+h*t := by
  field_simp
  nlinarith
#print axioms large_crossing
end Piercing


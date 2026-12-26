import Domain
namespace Piercing.Simplified

set_option maxHeartbeats 800000 in
theorem floorK (k t U z : ℝ) (hk : 1/4 ≤ k) (hu : k < 1/3) (ht : 0 < t) (hz : 0 < z) (h : 1+z ≤ t*(U-k)) (h' : (1+k)*t+1 < 1/k) : (2*k+k*(1+k)*z)/(1-k) < U := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < 1 - k := by linarith
  have h1 : k * (1 + k) * t < 1 - k := by
    have := mul_lt_mul_of_pos_left h' hk0
    rw [mul_one_div_cancel hk0.ne'] at this
    linarith [show k * ((1 + k) * t + 1) = k * (1 + k) * t + k by ring]
  have hU : 0 < U - k := by nlinarith
  have h2 : k * (1 + k) * (1 + z) < (1 - k) * (U - k) := by
    calc k * (1 + k) * (1 + z)
        ≤ k * (1 + k) * (t * (U - k)) := by gcongr
      _ = k * (1 + k) * t * (U - k) := by ring
      _ < (1 - k) * (U - k) := by gcongr
  rw [div_lt_iff₀ hk1]
  linarith [show 2 * k + k * (1 + k) * z = k * (1 + k) * (1 + z) + k * (1 - k) by ring,
            show U * (1 - k) = (1 - k) * (U - k) + k * (1 - k) by ring]
#print axioms floorK

set_option maxHeartbeats 800000 in
theorem limitK (k U z : ℝ) (hk : 1/4 ≤ k) (hu : k < 1/3) (hz : 0 < z) (h : (2*k+k*(1+k)*z)/(1-k) < U) : 2/3 < U ∧ 1+2*k*z-k^2*z^2 ≤ 2*U := by
  have hk0 : 0 < k := by linarith
  have h1 : 0 < 1 - k := by linarith
  have h' : 2 * k + k * (1 + k) * z < U * (1 - k) := (div_lt_iff₀ h1).mp h
  constructor
  · have hpos : 0 < k * (1 + k) * z := by positivity
    exact lt_of_mul_lt_mul_right (by linarith : (2 / 3) * (1 - k) < U * (1 - k)) h1.le
  · have hpos : 0 ≤ 4 * k ^ 2 * z + k ^ 2 * (1 - k) * z ^ 2 := by positivity
    have hmul : (1 + 2 * k * z - k ^ 2 * z ^ 2) * (1 - k) ≤ 2 * U * (1 - k) := by
      linarith [h', show (5 * k - 1) + (4 * k ^ 2 * z + k ^ 2 * (1 - k) * z ^ 2) =
        2 * (2 * k + k * (1 + k) * z) - (1 + 2 * k * z - k ^ 2 * z ^ 2) * (1 - k) by ring]
    exact le_of_mul_le_mul_right hmul h1
#print axioms limitK

set_option maxHeartbeats 800000 in
theorem decreaseK (k U Y v w : ℝ) (hk : 1/4 ≤ k) (hu : k < 1/3) (hl : 2/3 < U) (hy : 0 ≤ Y) (hy' : Y ≤ 1) (hv : 0 ≤ v) (hw : 0 ≤ w) (eq : v^2 = 1-k^2) (eq' : w^2 = 15/16) : 3/4*U+w*Y ≤ 3*k*U+v*Y := by
  have hw_lb : 1/2 ≤ w := by nlinarith
  have hv_le : v ≤ w := by nlinarith
  have hdiff : w - v ≤ 2 * (k - 1/4) := by
    have h1 : (w - v) * (w + v) = (k - 1/4) * (k + 1/4) := by nlinarith
    have h2 : 0 ≤ (k - 1/4) * (2 * (w + v) - (k + 1/4)) := by nlinarith
    nlinarith
  nlinarith
#print axioms decreaseK

set_option maxHeartbeats 800000 in
theorem capY (U Y w : ℝ) (hl : 2/3 < U) (hy : 0 ≤ Y) (eq : U^2+Y^2 = 1) (hw : 0 ≤ w) (eq' : w^2 = 15/16) (h : 3/4*U+w*Y < 1) : Y < 0.292 ∧ 0.956 < U := by
  have hY : Y < 0.292 := by
    by_contra hge
    have hge' : (0.292 : ℝ) ≤ Y := not_lt.mp hge
    have hY2_lo : (0.292 : ℝ) ^ 2 ≤ Y ^ 2 := by nlinarith
    have hY2_hi : Y ^ 2 ≤ 5 / 9 := by nlinarith
    have hwy : w ^ 2 * Y ^ 2 = 15 / 16 * Y ^ 2 := by rw [eq']
    have h1 : (3 / 4 * U) ^ 2 < (1 - w * Y) ^ 2 := by nlinarith
    have h2 : 32 * w * Y < 7 + 24 * Y ^ 2 := by nlinarith
    have h3 : (32 * w * Y) ^ 2 < (7 + 24 * Y ^ 2) ^ 2 := by nlinarith only [h2, mul_pos (sub_pos.mpr h2) (show 0 < 7 + 24 * Y ^ 2 + 32 * w * Y by positivity)]
    have h4 : 0 < 576 * Y ^ 4 - 624 * Y ^ 2 + 49 := by nlinarith
    have hprod : 0 ≤ (Y ^ 2 - 0.292 ^ 2) * (5 / 9 - Y ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hY2_lo) (sub_nonneg.mpr hY2_hi)
    nlinarith
  exact ⟨hY, by nlinarith⟩
#print axioms capY

set_option maxHeartbeats 800000 in
theorem capD (k d U z v Y : ℝ) (hk : 1/4 ≤ k) (hd : 0 < d) (hz : 0 < z) (a : 2*k*d*U < 1+z) (b : 1+z ≤ d*(1-k*U-v*Y)) : 3*k*U+v*Y < 1 ∧ (0.956 < U → d/(1+z) < 2.093) := by
  constructor
  · nlinarith
  · intro hU
    rw [div_lt_iff₀ (by linarith)]
    have h1 : 1 / 4 * 0.956 < k * U := by nlinarith
    nlinarith
#print axioms capD

set_option maxHeartbeats 800000 in
theorem shortX (l x t : ℝ) (hl : 1 < l) (hx : 0 ≤ x) (h : l ≤ 2+x) (ht : 0 < t) (p : 1 < t*(l-x)) : l*(1-t) ≤ 1+t*x := by
  have h1 : 0 < l - x := by nlinarith
  have h2 : (l - 1) * (l - x) ≤ l + x := by nlinarith
  have h3 : l + x ≤ t * (l - x) * (l + x) := by nlinarith
  nlinarith
#print axioms shortX

set_option maxHeartbeats 800000 in
theorem curveY (s B A a b u v w t : ℝ) (hs : A^2/B ≤ s) (hp : 0 < B) (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (ha : a^2+u^2 = 1) (hb : b^2+v^2 = 1) (hc : ((1-t)*a+t*b)^2+w^2 = 1) : A^2/B*t*(1-t)*(a-b)^2 ≤ 2*s*(w-((1-t)*u+t*v)) := by
  have ht1 : 0 ≤ 1 - t := by linarith
  have hu1 : u ≤ 1 := by nlinarith
  have hv1 : v ≤ 1 := by nlinarith
  have hw1 : w ≤ 1 := by nlinarith
  have h1 : t * (1 - t) * (a - b) ^ 2 ≤ w ^ 2 - ((1 - t) * u + t * v) ^ 2 := by
    have hmul : 0 ≤ t * (1 - t) * (u - v) ^ 2 := by positivity
    have heq : w ^ 2 - ((1 - t) * u + t * v) ^ 2 - t * (1 - t) * (a - b) ^ 2 =
        t * (1 - t) * (u - v) ^ 2 := by
      calc w ^ 2 - ((1 - t) * u + t * v) ^ 2 - t * (1 - t) * (a - b) ^ 2
          = (1 - ((1 - t) * a + t * b) ^ 2) - ((1 - t) * u + t * v) ^ 2 -
              t * (1 - t) * (a - b) ^ 2 := by linarith [hc]
        _ = (1 - t) * (a ^ 2 + u ^ 2) + t * (b ^ 2 + v ^ 2) -
              ((1 - t) * a + t * b) ^ 2 - ((1 - t) * u + t * v) ^ 2 -
              t * (1 - t) * (a - b) ^ 2 := by rw [ha, hb]; ring
        _ = t * (1 - t) * (u - v) ^ 2 := by ring
    linarith
  have h2 : 0 ≤ w - ((1 - t) * u + t * v) := by
    by_contra h
    have hm : 0 ≤ (1 - t) * u + t * v := by positivity
    have hnonneg : 0 ≤ t * (1 - t) * (a - b) ^ 2 := by positivity
    have hneg : (w - ((1 - t) * u + t * v)) * (w + ((1 - t) * u + t * v)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  have h3 : t * (1 - t) * (a - b) ^ 2 ≤ 2 * (w - ((1 - t) * u + t * v)) := by
    have hsum : w + ((1 - t) * u + t * v) ≤ 2 := by nlinarith
    nlinarith
  calc A ^ 2 / B * t * (1 - t) * (a - b) ^ 2
      = A ^ 2 / B * (t * (1 - t) * (a - b) ^ 2) := by ring
    _ ≤ A ^ 2 / B * (2 * (w - ((1 - t) * u + t * v))) := by gcongr
    _ ≤ s * (2 * (w - ((1 - t) * u + t * v))) := by gcongr
    _ = 2 * s * (w - ((1 - t) * u + t * v)) := by ring
#print axioms curveY

set_option maxHeartbeats 800000 in
theorem nearRate (L d w : ℝ) (hl : 0 ≤ L) (_hu : L < 1) (hd : 0 ≤ d) (hw : 0 ≤ w) : w ≤ min d (1+L*d) ↔ w^2-d^2+max 0 ((1-L^2)*d^2-2*L*d-1) ≤ 0 := by
  have h1 : 0 ≤ 1 + L * d := by positivity
  rcases le_total ((1 - L ^ 2) * d ^ 2 - 2 * L * d - 1) 0 with h | h
  · rw [max_eq_left h, min_eq_left (by nlinarith)]
    constructor <;> intro hw' <;> nlinarith
  · rw [max_eq_right h, min_eq_right (by nlinarith)]
    constructor <;> intro hw' <;> nlinarith
#print axioms nearRate
end Piercing.Simplified


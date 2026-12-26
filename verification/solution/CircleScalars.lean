import Domain
namespace Piercing.Inside

theorem upperSmall (z r : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 3/5) (hr : 2.5 ≤ r) (hr1 : r ≤ 2.8) : r^2-z^2 ≤ 5*(1+z)*(r*0.56-z) := by
  have h1 : 0 ≤ (r - 2.8 * z) * (2.8 - r) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ z * (2.84 - 4 * z) := mul_nonneg hz (by linarith)
  linarith [show 5 * (1 + z) * (r * 0.56 - z) - (r ^ 2 - z ^ 2) =
    (r - 2.8 * z) * (2.8 - r) + z * (2.84 - 4 * z) by ring]
#print axioms upperSmall

theorem upperLarge (z r : ℝ) (_hz : 0 ≤ z) (hz1 : z ≤ 1) (hr : 2.5 ≤ r) (hr1 : r ≤ 2.8) : r^2-z^2 ≤ 8*(r*0.6625-z) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr1),
    mul_nonneg (sub_nonneg.mpr hz1) (show 0 ≤ 7 - z by linarith)]
#print axioms upperLarge

theorem loss78 (z r c : ℝ) (_hz : 0 ≤ z) (hr : 2.5 ≤ r) (hr1 : r ≤ 2.8) (hc : 0.6018 ≤ c) (h : 8*(r*c-z) ≤ r^2-z^2) : 0.78 < z := by
  by_contra h'
  nlinarith [mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hc),
    mul_nonneg (show 0 ≤ 2.8 - r by linarith) (show 0 ≤ r - 2.0144 by linarith),
    mul_nonneg (show 0 ≤ 0.78 - z by linarith) (show 0 ≤ 7.22 - z by linarith)]
#print axioms loss78

theorem loss87 (z r c : ℝ) (_hz : 0 ≤ z) (hr : 2.5 ≤ r) (hr1 : r ≤ 2.8) (hc : 0.6293 ≤ c) (h : 8*(r*c-z) ≤ r^2-z^2) : 0.87 < z := by
  by_contra h_le
  push Not at h_le
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr1),
             mul_nonneg (show 0 ≤ r by linarith) (sub_nonneg.mpr hc),
             mul_nonneg (sub_nonneg.mpr h_le) (show 0 ≤ 7.13 - z by linarith)]
#print axioms loss87

theorem nearMix (s r a b c d : ℝ) (hs : 0 < s) (_hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hb : 0 ≤ b) (h : c+d ≤ s*(a-b)) (cost : r*(a-b) < c*(1+b)+d*(1+a)) : r < d+s*(1+b) := by
  have hab : 0 < a - b := by nlinarith
  have h1 : (c + d) * (1 + b) ≤ s * (a - b) * (1 + b) := mul_le_mul_of_nonneg_right h (by linarith)
  nlinarith
#print axioms nearMix

theorem farTaylor (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 0.48) : 1 < 1.25-1.25*q-0.175*q^2+4*(q^2/2-q^4/24) := by
  have hq2 : q ^ 2 ≤ 0.25 := by nlinarith
  have hq4 : q ^ 4 ≤ 0.25 * q ^ 2 := by
    have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    nlinarith [sq_nonneg q]
  nlinarith [sq_nonneg (q - 5 / 14), sq_nonneg q]
#print axioms farTaylor

theorem qTangent (x d : ℝ) (lo : -0.011 ≤ d) (hi : d ≤ 0.011) : 1 < 1.018+d*x+0.8*x^2 := by
  nlinarith [sq_nonneg (1.6 * x + d)]
#print axioms qTangent

theorem fourthProd (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : 1 < 5*(0.5+0.060*t)*(0.5-0.129*t) := by nlinarith
#print axioms fourthProd

theorem thirdProd (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : 1.25 ≤ 5*(0.5+0.060*t)*(0.5-0.032*t) := by
  nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
#print axioms thirdProd
end Piercing.Inside

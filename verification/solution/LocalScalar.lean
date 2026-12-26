import Domain
namespace Piercing.Simplified

set_option maxHeartbeats 1000000 in
theorem rootL (R z b E t U : ℝ) (r : 2 < R) (q : R < 4) (e : E = R-1) (_p : 0 ≤ z) (h : z^2 ≤ 1/2) (bp : 0 ≤ b) (be : b^2=z^2*(2*R-z^2)) (up : 0 ≤ U) (ue : U^2=E+(E-1)*z^2/2-z^4/4) (te : t=b/2+U) : 1 ≤ t ∧ t ≤ 2*Real.sqrt E := by
  have hE : 0 ≤ E := by linarith
  have hs : (2 * Real.sqrt E) ^ 2 = 4 * E := by
    rw [mul_pow, Real.sq_sqrt hE]
    ring
  have hsq : 0 ≤ 2 * Real.sqrt E := by positivity
  have hsum : b ^ 2 / 4 + U ^ 2 = E + E * z ^ 2 - z ^ 4 / 2 := by
    rw [be, ue, e]
    ring
  have ht : t ^ 2 = b ^ 2 / 4 + U ^ 2 + b * U := by
    rw [te]
    ring
  constructor
  · have hz : 0 ≤ z ^ 2 * (E - z ^ 2 / 2) := mul_nonneg (sq_nonneg z) (by linarith)
    have ht2 : t ^ 2 = E + z ^ 2 * (E - z ^ 2 / 2) + b * U := by
      rw [ht, hsum]
      ring
    nlinarith [mul_nonneg bp up]
  · have hz4 : 0 ≤ z ^ 4 := by positivity
    have hle : b ^ 2 / 4 + U ^ 2 ≤ 2 * E := by
      rw [hsum]
      nlinarith
    have ht2 : t ^ 2 ≤ 4 * E := by nlinarith [sq_nonneg (b / 2 - U)]
    nlinarith
#print axioms rootL

set_option maxHeartbeats 1000000 in
theorem rootY (R z b t U s : ℝ) (r : 2 < R) (p : 0 ≤ z) (h : z^2 ≤ 1/2) (sp : 0 < s) (se : s^2=R) (tp : 1 ≤ t) (te : t=b/2+U) (up : 0 ≤ U) (ue : U^2=R-1+(R-2)*z^2/2-z^4/4) (bl : 0.66*s*z ≤ b/2) : z^2/(2*t) ≤ 0.2*s*z := by
  have hu : (3 : ℝ) / 4 ≤ U := by
    have hz4 : z ^ 4 ≤ 1 / 4 := by nlinarith [sq_nonneg z]
    have hR : 0 ≤ (R - 2) * z ^ 2 := by nlinarith [sq_nonneg z]
    nlinarith
  have hs : (4 : ℝ) / 3 ≤ s := by nlinarith
  have hz : z ≤ 4 / 5 := by nlinarith
  have ht : 0.66 * s * z + 3 / 4 ≤ t := by linarith
  have h1 : 0.4 * s * (0.66 * s * z + 3 / 4) ≤ 0.4 * s * t := by nlinarith
  have h1' : 0.264 * R * z + 0.3 * s = 0.4 * s * (0.66 * s * z + 3 / 4) := by
    rw [← se]
    ring
  have h2 : 0.4 ≤ 0.3 * s := by linarith
  have h3 : 0.528 * z ≤ 0.264 * R * z := by nlinarith
  have hst : z ≤ 0.4 * s * t := by linarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith
#print axioms rootY

set_option maxHeartbeats 1000000 in
theorem polyQ (z : ℝ) (p : 0 ≤ z) (h : z^2 ≤ 1/2) : 0 ≤ 0.708*z-0.44*z^3 ∧ 0.708*z-0.44*z^3 < 0.346 ∧ 0.708*z-0.44*z^3 < 0.235+0.345*z^2 := by
  have hz : z ≤ 0.71 := by nlinarith
  refine ⟨by nlinarith, ?_, ?_⟩
  · have h2 : 0 ≤ (z - 0.7) ^ 2 * (z + 1.4) := by positivity
    have e2 : 0.34468 + 0.0612 * (z - 0.7) - (0.708 * z - 0.44 * z ^ 3) =
        0.44 * ((z - 0.7) ^ 2 * (z + 1.4)) := by ring
    linarith
  · have h3 : 0 ≤ (z - 0.5) ^ 2 * (0.44 * z + 0.785) := by positivity
    have e3 : 0.235 + 0.345 * z ^ 2 - (0.708 * z - 0.44 * z ^ 3) =
        (0.03875 - 0.033 * z) + (z - 0.5) ^ 2 * (0.44 * z + 0.785) := by ring
    linarith
#print axioms polyQ

set_option maxHeartbeats 1000000 in
theorem nearSlack (z e : ℝ) (p : 0 ≤ z) (h : z ≤ 0.4) (e0 : e=min 0.1 ((0.65-1.415*z)^2/2)) : z^2+e ≤ 0.17 ∧ (0.09+0.708*z-0.44*z^3)^2 ≤ 0.895^2*(z^2+e) := by
  subst e
  have hz2 : z ^ 2 ≤ 0.16 := by nlinarith
  have h1 : z ^ 2 + min 0.1 ((0.65 - 1.415 * z) ^ 2 / 2) ≤ 0.17 := by
    by_cases hz : z ≤ 0.25
    · have := min_le_left 0.1 ((0.65 - 1.415 * z) ^ 2 / 2)
      nlinarith
    · have := min_le_right 0.1 ((0.65 - 1.415 * z) ^ 2 / 2)
      nlinarith
  refine ⟨h1, ?_⟩
  have hL0 : 0 ≤ 0.09 + 0.708 * z - 0.44 * z ^ 3 := by nlinarith
  have h2a : (0.09 + 0.708 * z - 0.44 * z ^ 3) ^ 2 ≤ 0.895 ^ 2 * (z ^ 2 + 0.1) := by
    have hU : 0.09 + 0.708 * z - 0.44 * z ^ 3 ≤ 0.09 + 0.708 * z := by
      nlinarith [mul_nonneg p (sq_nonneg z)]
    exact le_trans (by nlinarith : (0.09 + 0.708 * z - 0.44 * z ^ 3) ^ 2 ≤ (0.09 + 0.708 * z) ^ 2)
      (by nlinarith [sq_nonneg (z - 0.21)])
  have h2b : (0.09 + 0.708 * z - 0.44 * z ^ 3) ^ 2 ≤
      0.895 ^ 2 * (z ^ 2 + (0.65 - 1.415 * z) ^ 2 / 2) := by
    have hT : 0.09 + 0.708 * z - 0.44 * z ^ 3 ≤ 0.12773 + 0.5463 * z := by
      nlinarith [mul_nonneg (sq_nonneg (z - 0.35)) (show 0 ≤ z + 0.7 by linarith)]
    exact le_trans (by nlinarith : (0.09 + 0.708 * z - 0.44 * z ^ 3) ^ 2 ≤ (0.12773 + 0.5463 * z) ^ 2)
      (by nlinarith [sq_nonneg (z - 0.336)])
  rcases le_total 0.1 ((0.65 - 1.415 * z) ^ 2 / 2) with hm | hm
  · rw [min_eq_left hm]; exact h2a
  · rw [min_eq_right hm]; exact h2b
#print axioms nearSlack

set_option maxHeartbeats 1000000 in
theorem midSlack (z : ℝ) (p : 0.4 ≤ z) (h : z^2 ≤ 1/2) : (0.086+0.708*z-0.44*z^3)^2 ≤ z^2*(0.88-0.44*z^2) := by
  have h0 : 0 ≤ 0.086 + 0.708 * z - 0.44 * z ^ 3 := by nlinarith
  have h1 : 0.086 + 0.708 * z - 0.44 * z ^ 3 ≤ z * (0.923 - 0.44 * z ^ 2) := by nlinarith
  have h2 : (0.923 - 0.44 * z ^ 2) ^ 2 ≤ 0.88 - 0.44 * z ^ 2 := by nlinarith [sq_nonneg z]
  calc (0.086 + 0.708 * z - 0.44 * z ^ 3) ^ 2
      ≤ (z * (0.923 - 0.44 * z ^ 2)) ^ 2 := by nlinarith
    _ = z ^ 2 * (0.923 - 0.44 * z ^ 2) ^ 2 := by ring
    _ ≤ z ^ 2 * (0.88 - 0.44 * z ^ 2) := by gcongr
#print axioms midSlack

set_option maxHeartbeats 1000000 in
theorem vertA (R d b : ℝ) (r : 2 < R) (q : R < 4) (low : 1.15 ≤ d) (hi : d ≤ R) (pos : 0 ≤ b) (e : b^2=d*(2*R-d)) : 2*R+3 ≤ 4*b ∧ (3.8 < R → 2*R+2.1^2-1 ≤ 2*2.1*b) := by
  have hb : 1.15 * (2 * R - 1.15) ≤ b ^ 2 := by nlinarith
  have hR : 0 ≤ (R - 2) * (4 - R) := by nlinarith
  constructor
  · have h : (2 * R + 3) ^ 2 ≤ (4 * b) ^ 2 := by nlinarith
    nlinarith
  · intro _
    have h : (2 * R + 2.1 ^ 2 - 1) ^ 2 ≤ (2 * 2.1 * b) ^ 2 := by nlinarith
    nlinarith
#print axioms vertA

set_option maxHeartbeats 1000000 in
theorem vertB (C S l : ℝ) (cp : 0 ≤ C) (ch : C ≤ 1/2) (sp : 0 ≤ S) (e : C^2+S^2=1) (low : 2 ≤ l) (high : l ≤ 2.1) : (l^2-1)*(1-C) ≤ 4*(l*S-1) := by
  have hS : 1 - C / 3 ≤ S := by
    have hsq : (1 - C / 3) ^ 2 ≤ S ^ 2 := by nlinarith
    nlinarith
  have h1 : 0 ≤ (l - 1) * (3 - l) := by nlinarith
  have h2 : 0 ≤ C * (l ^ 2 - 4 / 3 * l - 1) :=
    mul_nonneg cp (by nlinarith)
  nlinarith
#print axioms vertB

set_option maxHeartbeats 1000000 in
theorem diagB (R d y b : ℝ) (lo : 2 ≤ R) (hi : R ≤ 4) (dl : 0.8 ≤ d) (du : d ≤ 1.15) (b2 : b^2=d*(2*R-d)) (bp : 0 ≤ b) (y2 : 1.25*R ≤ y^2) (yp : 0 ≤ y) : (R-d-0.25)^2+(max 0 (b-y))^2 ≤ (R-1)^2 := by
  by_cases h : b ≤ y
  · rw [max_eq_left (sub_nonpos.mpr h)]
    nlinarith
  · push Not at h
    rw [max_eq_right (sub_nonneg.mpr h.le)]
    have hyb : y ^ 2 ≤ b ^ 2 := by nlinarith
    have hC : 1.5 * R + 0.5 * d - 0.9375 ≤ b ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr dl) (sub_nonneg.mpr du)]
    have g0 : 0 ≤ 5 * R * (0.8 * (2 * R - 0.8)) - (2.75 * R + 0.5 * 0.8 - 0.9375) ^ 2 := by
      nlinarith
    have g1 : 0 ≤ 5 * R * (1.15 * (2 * R - 1.15)) - (2.75 * R + 0.5 * 1.15 - 0.9375) ^ 2 := by
      nlinarith
    have hf0 : 0 ≤ 4 * b ^ 2 * (1.25 * R) - (2.75 * R + 0.5 * d - 0.9375) ^ 2 := by
      have hterm : 0 ≤ 0.35 * (5 * R + 0.25) * ((d - 0.8) * (1.15 - d)) :=
        mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.mpr dl) (sub_nonneg.mpr du))
      have hident :
          0.35 * (4 * b ^ 2 * (1.25 * R) - (2.75 * R + 0.5 * d - 0.9375) ^ 2) =
          (1.15 - d) * (5 * R * (0.8 * (2 * R - 0.8)) - (2.75 * R + 0.5 * 0.8 - 0.9375) ^ 2) +
          (d - 0.8) * (5 * R * (1.15 * (2 * R - 1.15)) - (2.75 * R + 0.5 * 1.15 - 0.9375) ^ 2) +
          0.35 * (5 * R + 0.25) * ((d - 0.8) * (1.15 - d)) := by
        rw [b2]; ring
      linarith [mul_nonneg (sub_nonneg.mpr du) g0, mul_nonneg (sub_nonneg.mpr dl) g1]
    have hf : 0 ≤ 4 * b ^ 2 * y ^ 2 - (y ^ 2 + 1.5 * R + 0.5 * d - 0.9375) ^ 2 := by
      have hdiff :
          4 * b ^ 2 * y ^ 2 - (y ^ 2 + 1.5 * R + 0.5 * d - 0.9375) ^ 2 -
          (4 * b ^ 2 * (1.25 * R) - (2.75 * R + 0.5 * d - 0.9375) ^ 2) =
          (y ^ 2 - 1.25 * R) *
          (4 * b ^ 2 - y ^ 2 - 1.25 * R - 2 * (1.5 * R + 0.5 * d - 0.9375)) := by
        ring
      have hpos : 0 ≤ (y ^ 2 - 1.25 * R) *
          (4 * b ^ 2 - y ^ 2 - 1.25 * R - 2 * (1.5 * R + 0.5 * d - 0.9375)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have h2by : 0 ≤ 2 * b * y := by positivity
    have hlin : y ^ 2 + 1.5 * R + 0.5 * d - 0.9375 ≤ 2 * b * y := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have hgoal : (R - d - 0.25) ^ 2 + (b - y) ^ 2 - (R - 1) ^ 2 =
        y ^ 2 + 1.5 * R + 0.5 * d - 0.9375 - 2 * b * y := by
      linear_combination b2
    linarith
#print axioms diagB

set_option maxHeartbeats 1000000 in
theorem smallA (R d b : ℝ) (r : 1 < R) (rh : R ≤ 2) (p : 0 < d) (h : d < 1) (bp : 0 ≤ b) (be : b^2=d*(2*R-d)) : b < 1+Real.sqrt (2*d-d^2) ∧ 0 ≤ (1+Real.sqrt d)^2-b*(1+Real.sqrt d)+1-(R-d) := by
  constructor
  · have hs : Real.sqrt (2 * d - d ^ 2) ^ 2 = 2 * d - d ^ 2 :=
      Real.sq_sqrt (by nlinarith)
    have hsn : 0 ≤ Real.sqrt (2 * d - d ^ 2) := Real.sqrt_nonneg _
    have hds : d < Real.sqrt (2 * d - d ^ 2) := by nlinarith
    nlinarith
  · have ht : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith)
    have htn : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
    have hb : b ≤ 2 * Real.sqrt d := by nlinarith
    nlinarith
#print axioms smallA
end Piercing.Simplified

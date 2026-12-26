import Domain
namespace Piercing.Simplified

set_option maxHeartbeats 800000 in
theorem negRange (R D Y y : ℝ) (lo : 1.414 ≤ R) (hi : R ≤ 4) (ds : D=max 1 (0.44*R) ∨ (D=100/87 ∧ R ≤ 3.2) ∨ (D=4/3 ∧ 3.2 ≤ R)) (yp : 0 ≤ y) (y2 : y^2=R-1) (Yp : 0 ≤ Y) (Y2 : Y^2=2.4*D-1.44) : (y-Y)^2 ≤ 0.4*D-0.04 := by
  have h1 : 0.5 * R + D - 1.2 ≤ y * Y :=
    le_of_sq_le_sq (by
      rw [mul_pow, y2, Y2]
      rcases ds with rfl | ⟨rfl, hR⟩ | ⟨rfl, hR⟩
      · rcases le_total (0.44 * R) 1 with h | h
        · rw [max_eq_left h]; nlinarith
        · rw [max_eq_right h]; nlinarith
      · nlinarith
      · nlinarith) (mul_nonneg yp Yp)
  nlinarith
#print axioms negRange

set_option maxHeartbeats 800000 in
theorem negLow (R y : ℝ) (lo : 1.414 ≤ R) (hi : R ≤ 4) (yp : 0 ≤ y) (y2 : y^2=R-1) : 2*R/3 ≤ 2*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi),
    show 0 ≤ 3 * y + R by linarith]
#print axioms negLow

set_option maxHeartbeats 800000 in
theorem diagonalOne (r d b t : ℝ) (l : 1/4 ≤ r) (u : r ≤ 1/2) (p : 0.5 ≤ d) (h : d ≤ 0.8) (e : b^2=d*(2-d*r)) (g : t=1.555-(r-1/4)/2) : b*t ≤ t^2+(1+d)*r-1 ∧ 1.5*t^2+0.5*r ≤ 2*1.21*t := by
  have hb2 : b ^ 2 ≤ (2/3 + 2/3 * d) ^ 2 := by
    nlinarith [sq_nonneg (d - 0.8), mul_nonneg (sq_nonneg d) (sub_nonneg.mpr l)]
  have hb : b ≤ 2/3 + 2/3 * d := by nlinarith
  constructor
  · rw [g]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1.555-(r-1/4)/2 by linarith),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2/3*(1.555-(r-1/4)/2)-r by linarith),
      sq_nonneg (r - 1/4)]
  · rw [g]
    nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
#print axioms diagonalOne

set_option maxHeartbeats 800000 in
theorem diagonalTwo (r d b t : ℝ) (l : 1/4 ≤ r) (u : r ≤ 1/2) (p : 0.8 ≤ d) (h : d ≤ 1.15) (e : b^2=d*(2-d*r)) (g : t=1.68-(r-1/4)/2) : b*t ≤ t^2+(1+d)*r-1 ∧ 1.25*t^2+0.75*r ≤ 2*1.11*t := by
  have hb2 : b ^ 2 ≤ (0.829 + 0.5 * d) ^ 2 := by
    nlinarith [sq_nonneg (d - 1.171), mul_nonneg (sq_nonneg d) (sub_nonneg.mpr l)]
  have hb : b ≤ 0.829 + 0.5 * d := by nlinarith
  subst t
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 1.68-(r-1/4)/2 by linarith),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 0.5 * (1.68-(r-1/4)/2) - r by linarith),
      sq_nonneg (r - 1/4)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)]
#print axioms diagonalTwo

set_option maxHeartbeats 800000 in
theorem ground (R D T a s u : ℝ) (l : 2 ≤ R) (_h : R ≤ 4) (de : D=max 1 (0.44*R)) (te : T=2*D-1) (ap : 0 ≤ a) (ae : a^2=R-1) (sp : 0 ≤ s) (se : s^2=R) (up : 0 ≤ u) (ue : u^2=T) : u ≤ a ∧ a ≤ u+0.086*s := by
  rcases le_total (0.44 * R) 1 with hD | hD
  · rw [max_eq_left hD] at de
    subst de te
    have hu : u = 1 := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    have h1 : 0.992604 * R - 2 ≤ 0.172 * s := by
      by_cases hc : 0.992604 * R - 2 ≤ 0
      · linarith
      · have hq : (0.992604 * R - 2) ^ 2 ≤ (0.172 * s) ^ 2 := by
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr l) (by linarith : R - 25 / 11 ≤ 0)]
        nlinarith
    nlinarith
  · rw [max_eq_right hD] at de
    subst de te
    refine ⟨by nlinarith, ?_⟩
    have h1 : 0.112604 * R ≤ 0.172 * (u * s) := by
      have hq : (0.112604 * R) ^ 2 ≤ (0.172 * (u * s)) ^ 2 := by
        have hlin : 0.112604 * 0.112604 * R ≤ 0.172 * 0.172 * (2 * (0.44 * R) - 1) := by linarith
        nlinarith [mul_le_mul_of_nonneg_right hlin (by linarith : (0 : ℝ) ≤ R),
          show (u * s) ^ 2 = (2 * (0.44 * R) - 1) * R by rw [mul_pow, ue, se]]
      nlinarith [mul_nonneg up sp]
    nlinarith
#print axioms ground

set_option maxHeartbeats 800000 in
theorem groundDiag (R T u y x : ℝ) (l : 2 ≤ R) (h : R ≤ 4) (te : T=2*max 1 (0.44*R)-1) (up : 0 ≤ u) (ue : u^2=T) (yp : 1 ≤ y) (ye : y^2 ≤ 1.5*R) (xp : 1/4 ≤ x) (xh : x ≤ 1/2) : (y-u)^2 ≤ (1-x)*(T+x) := by
  have hT1 : 1 ≤ T := by linarith [le_max_left (1 : ℝ) (0.44 * R)]
  have hT2 : T ≤ 2.52 := by
    have : max (1 : ℝ) (0.44 * R) ≤ 1.76 := max_le (by linarith) (by linarith)
    linarith
  have hu1 : 1 ≤ u := by nlinarith
  have hu2 : u ≤ 1.6 := by nlinarith
  have hRHS : 3 / 4 ≤ (1 - x) * (T + x) := by nlinarith
  have hyu : y ≤ u + 0.865 := by
    rcases le_total 1 (0.44 * R) with hm | hm
    · rw [max_eq_right hm] at te
      have hsq : y ^ 2 ≤ (u + 0.865) ^ 2 := by nlinarith
      nlinarith
    · rw [max_eq_left hm] at te
      have hsq : y ^ 2 ≤ (u + 0.865) ^ 2 := by nlinarith
      nlinarith
  nlinarith
#print axioms groundDiag

set_option maxHeartbeats 800000 in
theorem nearAbove (z a s b : ℝ) (zp : 0 ≤ z) (zh : z^2 ≤ 0.5) (sp : 0 < s) (hi : 0.707*s ≤ a) (bh : b ≤ 1.415*s*z) : b < a+s*(0.708*z-0.44*z^3) := by
  have h3 : z ^ 3 ≤ 0.5 * z := by nlinarith [mul_nonneg zp (sub_nonneg.mpr zh)]
  have hz : z < 0.75 := by nlinarith
  have h0 : 0 < 0.707 - 0.707 * z - 0.44 * z ^ 3 := by linarith
  nlinarith [mul_pos sp h0]
#print axioms nearAbove

set_option maxHeartbeats 800000 in
theorem nearBelow (R a s : ℝ) (l : 2 ≤ R) (h : R ≤ 4) (ap : 0 ≤ a) (ae : a^2=R-1) (sp : 0 ≤ s) (se : s^2=R) : 1+(a+0.346*s)^2 ≤ R^2 ∧ (a+0.346*s)^2 ≤ 6 := by
  constructor
  · nlinarith [sq_nonneg (a - s)]
  · have ha : a ≤ 7 / 4 := by nlinarith
    have hs : s ≤ 2 := by nlinarith
    have hsum : a + 0.346 * s ≤ 2.442 := by linarith
    have hpos : 0 ≤ a + 0.346 * s := by linarith
    nlinarith
#print axioms nearBelow

set_option maxHeartbeats 800000 in
theorem nearShift (R D Y e : ℝ) (l : 2 ≤ R) (h : R ≤ 4) (de : D=max 1 (0.44*R)) (ep : 0 ≤ e) (eh : e ≤ 0.1) (ye : Y^2=2*D-1+2*(D-1)*e-e^2) : 0.65^2*(R+D-1) ≤ Y^2 ∧ Y^2 ≤ R-1 := by
  rw [ye, de]
  rcases le_total (0.44 * R) 1 with hd | hd
  · rw [max_eq_left hd]
    constructor <;> nlinarith
  · rw [max_eq_right hd]
    constructor <;> nlinarith
#print axioms nearShift

set_option maxHeartbeats 800000 in
theorem nearChord (R D z e : ℝ) (_l : 2 ≤ R) (_h : R ≤ 4) (de : D=max 1 (0.44*R)) (_ep : 0 ≤ e) (zh : z^2+e ≤ 0.17) : 0.895^2*R ≤ 2*D-z^2-e := by
  rw [de]
  rcases le_total 1 (0.44 * R) with hR | hR
  · rw [max_eq_right hR]
    norm_num at hR zh ⊢
    linarith
  · rw [max_eq_left hR]
    norm_num at hR zh ⊢
    linarith
#print axioms nearChord
end Piercing.Simplified

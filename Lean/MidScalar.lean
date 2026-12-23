import SweepData
namespace Piercing.Mid
variable {l r H c t m p a ε b u z j h v : ℝ}

theorem Test.pos (T : Test l r H c t m p a ε b) : 0 < c := by linarith only [T.width]

theorem Test.inside (T : Test l r H c t m p a ε b) (hz : 0 ≤ z)
    (ang : a+p*z ≤ u) : u-ε ≤ (1+z)*(u-c*z) := by
  have h := mul_le_mul_of_nonneg_left ang hz
  have hp := sub_pos.mpr T.steep
  rcases T.shift with g|g
  · linarith only [h,mul_le_mul_of_nonneg_right g hz,
      mul_nonneg hp.le (sq_nonneg z),T.err]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left h hp.le,g,sq_nonneg (2*(p-c)*z+(a-c))]

theorem Test.interval (T : Test l r H c t m p a ε b) (ha : a ≤ u) (hb : u ≤ b) :
    0 ≤ quad c m ε u := by
  rcases (ha.trans hb).eq_or_lt with e|e
  · rw [← ha.antisymm (hb.trans e.ge)];exact T.left
  have pp : 0 ≤ (1-m^2)+(2*c+m)^2 := by
    nlinarith only [T.mn,T.neg,sq_nonneg (2*c+m)]
  have hv := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (mul_nonneg (sub_pos.mpr e).le pp)
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr e)
  have A := mul_nonneg (sub_nonneg.mpr hb) T.left
  have B := mul_nonneg (sub_nonneg.mpr ha) T.right
  unfold quad at A B ⊢
  linarith only [A,B,hv]

theorem Test.sufficient (T : Test l r H c t m p a ε b)
    (hz : 0 ≤ z) (ang : a+p*z ≤ u) (hu : u ≤ 1)
    (hj : H ≤ j) (ha : m*u + Real.sqrt (1-m^2)*Real.sqrt (1-u^2) ≤ j) :
    1 ≤ 2*c*(1+z)*(u-c*z)+j := by
  have lo : a ≤ u := by linarith only [ang,mul_nonneg (T.pos.trans T.steep).le hz]
  have lower := mul_le_mul_of_nonneg_left (T.inside hz ang) T.pos.le
  rcases le_total b u with le|le
  · linarith only [hj,T.upper,lower,mul_le_mul_of_nonneg_left le T.pos.le]
  have hm : 0 ≤ 1-m^2 := by nlinarith only [T.mn,T.neg]
  have h : 0 ≤ 1-u^2 := by nlinarith only [T.start,lo,hu]
  have he : 1+2*c*ε-(2*c+m)*u ≤ Real.sqrt (1-m^2)*Real.sqrt (1-u^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hm,Real.sq_sqrt h]
    exact sub_nonneg.mp (T.interval lo le)
  linarith only [he,ha,lower]

theorem Test.angle (T : Test l r H c t m p a ε b) {ρ s : ℝ} (hp : 0 < ρ)
    (hs : 0 < s) (hz : 0 < z) (hm : m ≤ h)
    (g : (1+h)*s < ρ/c-ρ) (pr : (1+z)*ρ ≤ (u-h)*s) :
    a+p*z < u ∧ h < u := by
  have h1 := pos_of_mul_pos_left ((mul_pos (by linarith : 0 < 1+z) hp).trans_le pr) hs.le
  have h2 : (1+m)*s < ρ/c-ρ := by linarith only [g,mul_le_mul_of_nonneg_right hm hs.le]
  have h3 : (1+m)*s*c < ρ*(1-c) := by
    rw [lt_sub_iff_add_lt,lt_div_iff₀ T.pos] at h2
    linarith only [h2]
  have h4 : p*s < ρ := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr T.top).le
    linarith only [h3,mul_le_mul_of_nonneg_right T.slope hs.le]
  refine ⟨?_,sub_pos.mp h1⟩
  apply lt_of_mul_lt_mul_right _ hs.le
  linarith only [mul_lt_mul_of_pos_left h4 (by linarith : 0 < 1+z),pr,
    mul_le_mul_of_nonneg_right T.base hs.le,mul_le_mul_of_nonneg_right hm hs.le]

#print axioms Test.sufficient
end Piercing.Mid

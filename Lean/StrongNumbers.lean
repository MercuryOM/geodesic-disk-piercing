import Polys
namespace Piercing.Inside
noncomputable section
def reach (t z : ℝ) := num z / den t z

variable {t z a : ℝ}

theorem den_pos (ht : 0 ≤ t) (hu : z ≤ 1) : 0 < den t z := by unfold den; linarith
theorem num_pos (hz : 0 ≤ z) (hu : z ≤ 1) : 0 < num z := by unfold num; nlinarith
theorem reach_pos (ht : 0 ≤ t) (hz : 0 ≤ z) (hu : z ≤ 1) : 0 < reach t z :=
  div_pos (num_pos hz hu) (den_pos ht hu)

private theorem combine {x y : ℝ} (h : 0 ≤ a) (ha : a ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1-a)*x+a*y := by
  rcases h.eq_or_lt with e|e
  · simpa [← e] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ha) hx.le) (mul_pos e hy)

set_option maxHeartbeats 900000 in
theorem test_both (ht : 0 ≤ t) (hz : 5/16 ≤ z) (hle : t ≤ z) (hu : z ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : 0 < testV t z a ∧ 0 < testT t z a := by
  have h0 := num_pos (by linarith : 0 ≤ z) hu
  have hh := mul_nonneg h0.le (mul_nonneg ha (sub_nonneg.mpr ha'))
  have c1 := combine ha ha' (testV0 ht hz hle hu) (testV1 ht hz hle hu)
  have c2 := combine ha ha' (testT0 ht hz hle hu) (testT1 ht hz hle hu)
  unfold testV cap at c1
  unfold testT cap at c2
  constructor
  · unfold testV cap
    linarith only [hh,c1]
  unfold testT cap
  linarith only [hh,c2]

theorem end_bounds (ht : 0 ≤ t) (hz : 5/16 ≤ z) (hle : t ≤ z) (hu : z ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    reach t z * ((cap t a)^2/2) < z+a ∧
    1.5*(reach t z*((cap t a)^2/2)) + (reach t z-4)*(2.5*cap t a) <
      (reach t z-2.5)*(z+a) := by
  obtain ⟨p,q⟩ := test_both ht hz hle hu ha ha'
  have hd := den_pos ht hu
  have e : den t z * reach t z = num z := mul_div_cancel₀ _ hd.ne'
  unfold testV at p
  unfold testT at q
  constructor
  · apply lt_of_mul_lt_mul_left _ hd.le
    rw [← mul_assoc,e]
    linarith only [p]
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [mul_add,← mul_assoc _ 1.5, mul_right_comm _ _ (reach t z * _),
    ← mul_assoc _ (reach t z),e,← mul_assoc _ (reach t z - 4),mul_sub,e,
    ← mul_assoc _ (reach t z - 2.5),mul_sub,e]
  linarith only [q]

/-- For a point (1-λ)V+λp outside the radius-four disk, the triangle
    inequality gives λ(b-2.5) ≤ b-4. Both ends of this λ interval satisfy
    the projection test. -/
theorem outer_test {b g h D L Y : ℝ}
    (hv : b*g < D)
    (hend : 1.5*(b*g)+(b-4)*(2.5*h) < (b-2.5)*D)
    (hL : 0 ≤ L) (hL' : L ≤ 1) (far : 4 ≤ (1-L)*b+L*2.5)
    (hy : Y ≤ (1-L)*(b*g)+L*(2.5*h)) : Y < D := by
  have hb : 4 ≤ b := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hL') (sub_nonneg.mpr h.le)]
  have h1 : 0 ≤ (b-4)-L*(b-2.5) := by linarith
  by_cases he : b = 4
  · have hz : L = 0 := by rw [he] at h1;linarith
    rw [hz] at hy
    linarith
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hb)
  rcases hL.eq_or_lt with e|e
  · rw [← e] at hy
    exact mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr (hb.lt_of_ne (Ne.symm he)))
  linarith only [mul_lt_mul_of_pos_left hend e,mul_le_mul_of_nonneg_left hv.le h1,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb)]

end
end Piercing.Inside

import QuadSecond
namespace Piercing.Long
variable {ρ l D Z : ℝ}

theorem edge_value (hp : 0 < ρ) (hz : ρ ≤ Z) (hd : ρ ≤ D)
    (size : l^2 = ρ*Z) (bound : 4*D*(D+Z-ρ)-Z^2-Z*ρ+ρ^2 ≥ 0) :
    Test ρ l l Z D := by
  have p : l^2 ≤ Z^2 := by linarith only [size,mul_le_mul_of_nonneg_right hz (hp.le.trans hz)]
  refine ⟨hp.trans_le hd,by linarith,?_,p,Or.inr ?_⟩
  · rw [show 2*l-l=l by ring]
    nlinarith only [p,hz,hp,hd]
  rw [show 2*l-l=l by ring,← sq l,size]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) hp.le) bound]

theorem edge_small (hp : 0 < ρ) (hz : ρ ≤ Z) (hu : Z ≤ 3.2*ρ)
    (size : l^2 = ρ*Z) : Test ρ l l Z ρ := by
  apply edge_value hp hz le_rfl size
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (hp.le.trans hz),
    mul_le_mul_of_nonneg_right hu hp.le,sq_nonneg ρ]

theorem edge_big (hp : 0 < ρ) (hz : ρ ≤ Z) (hu : Z ≤ 4*ρ)
    (size : l^2 = ρ*Z) : Test ρ l l Z (1.25*ρ) := by
  apply edge_value hp hz (by linarith) size
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (hp.le.trans hz),sq_nonneg ρ]

theorem side_estimate {c x y z : ℝ} (hc : 1/2 ≤ c)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : y^2 + c^2 = 1) (hz : z^2+x^2 = 1)
    (h : y*z ≤ 0) :
    c*x+y*z ≤ c ∧ 2*c*(c*x+y*z)-x ≤ 2*c^2-1 := by
  have cp : 0 ≤ c := by linarith
  have h1 := mul_nonpos_of_nonneg_of_nonpos cp h
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx1 cp,h]
  rcases le_total 1 (2*c^2) with he|he
  · linarith only [h1,mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr he)]
  have yl : 0.5 ≤ |y| := by nlinarith only [sq_abs y,abs_nonneg y,hy,he]
  have zl : 1-x ≤ |z| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs]
    linarith only [hz,mul_nonneg hx (sub_nonneg.mpr hx1)]
  have pr := mul_le_mul yl zl (sub_nonneg.mpr hx1) (abs_nonneg y)
  rw [← abs_mul,abs_of_nonpos h] at pr
  have sq : 1/4 ≤ c^2 := by nlinarith only [hc]
  linarith only [pr,mul_nonneg (sub_nonneg.mpr sq) (sub_nonneg.mpr hx1),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) h]

#print axioms edge_value
end Piercing.Long

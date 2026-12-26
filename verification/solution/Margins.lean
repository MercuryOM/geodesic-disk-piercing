import Domain
namespace Piercing.Simplified
variable {d r z t l R D m a w : ℝ}

/-- Chapter III, (1). The loss cap is an independent hypothesis. -/
def CircleInput (d z : ℝ) : Prop :=
  0 < z ∧ z ≤ 1 ∧ min 4 (5/2*(1+z)) ≤ d

theorem circle_of_ratio (hd : 0 < d) (hz : z = d-r) (hp : 0 < z) (hb : z ≤ 1)
    (hh : 3/5 ≤ (r-1)/d) : CircleInput d z := by
  refine ⟨hp,hb,le_trans (min_le_right _ _) ?_⟩
  linarith [(le_div_iff₀ hd).mp hh]

theorem ratio_control : (3:ℝ)/5 < (9-1)/12 ∧ ¬ CircleInput 12 (12-9) ∧
    (14:ℝ)/5 < 12-9 := by norm_num [CircleInput]

/-- Chapter IV (2), at a cut on the inner circle. No lower bound D on a. -/
theorem cut_margin (ht : 0 < t) (ht' : t ≤ 1) (hl : 0 ≤ l) (hR : l ≤ R)
    (hD : D ≤ R) (hm : 0 ≤ m) (budget : l^2*t*(1-t) ≤ m*(2*D-m))
    (lo : R-t*l+m ≤ a) (hi : a ≤ R) :
    l^2*t*(1-t) ≤ m*(2*a-m)+(1-t)*(R^2-a^2) := by
  have top : l^2*t*(1-t) ≤ m*(2*R-m) := by nlinarith
  have h := mul_le_of_le_one_left hl ht'
  have bottom : l^2*t*(1-t) ≤
      m*(2*(R-t*l+m)-m)+(1-t)*(R^2-(R-t*l+m)^2) := by
    have p := mul_nonneg (mul_nonneg ht.le (show 0 ≤ l-t*l+m by linarith))
      (show 0 ≤ 2*R-l-t*l+m by linarith)
    linarith only [p]
  by_cases hs : 0 ≤ 2*m-(1-t)*(a+R)
  · linarith only [bottom,mul_nonneg (sub_nonneg.mpr lo)
      (show 0 ≤ 2*m-(1-t)*(a+(R-t*l+m)) by
        nlinarith [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ R-(R-t*l+m) by linarith)])]
  linarith only [top,mul_nonneg (sub_nonneg.mpr hi) (neg_nonneg.mpr (le_of_not_ge hs))]

theorem chord_hit (ht : 0 < t) (ha : 0 ≤ a) (hq : 0 ≤ r)
    (hm : r ≤ a-m) (eq : t*w^2 = r^2-(1-t)*d^2+l^2*t*(1-t))
    (budget : l^2*t*(1-t) ≤ m*(2*a-m)+(1-t)*(d^2-a^2)) : w ≤ a := by
  have h : t*w^2 ≤ t*a^2 := by
    linarith only [eq,budget,pow_le_pow_left₀ hq hm 2]
  nlinarith [le_of_mul_le_mul_left h ht]

theorem left_height {x y : ℝ} (ht : 0 < t) :
    1 ≤ ((1-t^2)*x+2*t*y)/(1+t^2) ↔ ((1+x)*t+(1-x)/t)/2 ≤ y := by
  rw [le_div_iff₀ (by positivity : 0 < 1+t^2), div_le_iff₀ (by norm_num : (0:ℝ)<2),
    ← le_sub_iff_add_le', div_le_iff₀ ht]
  constructor <;> intro h <;> linarith only [h]

#print axioms cut_margin
#print axioms chord_hit
#print axioms circle_of_ratio
#print axioms ratio_control
#print axioms left_height
end Piercing.Simplified

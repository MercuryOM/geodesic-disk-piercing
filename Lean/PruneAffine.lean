import PruneMiss
namespace Piercing.Prune
variable {s t d z U ρ c Z P S T m : ℝ}

theorem Miss.basic (w : Miss s t d z U) (h : Constraint s t z U (ρ-c*t)) (hc : c ≤ 1) (hp : 0 < ρ) :
    (1-c)*(ρ+z) ≤ (s-ρ)*(U+c) ∧ ρ+z-s ≤ s*U := by
  have g : ρ+z ≤ t*(U+c) := by linarith only [h.2]
  have p : (1-c)*t < s-ρ := by linarith only [h.1]
  have a := nonneg_of_mul_nonneg_right ((add_pos hp w.pos).le.trans g) w.tp
  constructor
  · linarith only [mul_le_mul_of_nonneg_right p.le a,
      mul_le_mul_of_nonneg_left g (sub_nonneg.mpr hc)]
  have aux : 0 ≤ U+1 := by linarith only [(abs_le.mp w.unit).1]
  linarith only [g,mul_le_mul_of_nonneg_left hc w.tp.le,mul_le_mul_of_nonneg_right w.small.le aux]

def Cap (s ρ Z P S T : ℝ) : Prop :=
  s ≤ S ∧ P < S-ρ+Z ∧ (S-ρ+Z)^2-Z^2 ≤ 2*T*(S-ρ+Z-P)

theorem cap_upper (h : Cap s ρ Z P S T) (ht : t+(ρ+m-Z) < s)
    (hm : 0 ≤ m) (eq : m^2 = Z^2+t^2-2*t*P) : t < T := by
  have hi : m < S-ρ+Z-t := by linarith only [h.1,ht]
  apply lt_of_mul_lt_mul_right _ (sub_pos.mpr h.2.1).le
  linarith only [pow_lt_pow_left₀ hi hm (show (2:ℕ) ≠ 0 by decide),eq,h.2.2]

theorem cap_left (h : Cap s ρ Z P S T) (tp : t < T) (le : T ≤ P)
    (hm : 0 ≤ m) (eq : m^2 = Z^2+t^2-2*t*P) : s-T ≤ ρ+m-Z := by
  by_contra! a
  have b : m < S-ρ+Z-T := by linarith only [a,h.1]
  have q : Z^2+T^2-2*T*P ≤ m^2 := by
    linarith only [eq,mul_nonneg (sub_nonneg.mpr tp.le)
      (show 0 ≤ 2*P-t-T by linarith only [tp,le])]
  linarith only [pow_lt_pow_left₀ b hm (show (2:ℕ) ≠ 0 by decide),q,h.2.2]

theorem angular (h : Cap s ρ Z P S T)
    (b : Constraint s t z U (ρ+m-Z)) (hm : 0 ≤ m) (eq : m^2 = Z^2+t^2-2*t*P)
    (ts : T ≤ s) (zp : 0 < z) :
    t < T ∧ (T ≤ P → 0 < t → z+s-T ≤ T*U) ∧
    (0 ≤ U → z+ρ+Real.sqrt (Z^2-P^2)-Z ≤ T*U) := by
  have lt := cap_upper h b.1 hm eq
  refine ⟨lt,?_,?_⟩
  · intro p ht
    have le := cap_left h lt p hm eq
    have u : 0 ≤ U := nonneg_of_mul_nonneg_right
      (show 0 ≤ t*U by linarith only [b.2,le,ts,zp]) ht
    linarith only [le,b.2,mul_le_mul_of_nonneg_right lt.le u]
  intro u
  have g := (Real.sqrt_le_iff).mpr ⟨hm,show Z^2-P^2 ≤ m^2 by linarith only [eq,sq_nonneg (t-P)]⟩
  linarith only [b.2,g,mul_le_mul_of_nonneg_right lt.le u]

theorem Miss.far (w : Miss s t d z U) (line : s^2+2*d*z ≤ 2*d*s*U) : False := by
  linarith only [line,w.failed,sq_nonneg z]

theorem Miss.near (w : Miss s t d z U) {b : ℝ}
    (hp : 0 < ρ) (bd : ρ+z ≤ d*b) (low : s*U-z ≥ 0)
    (test : (s^2-z^2)*b ≤ 2*(s*U-z)*(ρ+z)) : False := by
  have bp := pos_of_mul_pos_right ((add_pos hp w.pos).trans_le bd) (w.pos.le.trans w.le)
  linarith only [test,mul_le_mul_of_nonneg_left bd low,mul_lt_mul_of_pos_right w.failed bp]

#print axioms Miss.basic
#print axioms angular
#print axioms Miss.near
end Piercing.Prune


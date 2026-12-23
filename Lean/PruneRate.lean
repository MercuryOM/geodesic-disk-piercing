import PruneAffine
namespace Piercing.Prune
variable {R C S X Y d v z ρ L b s t U l u D : ℝ}

structure Path (R C S X Y d v z ρ L : ℝ) : Prop where
  unit : C^2+S^2 = 1
  ray : X^2+Y^2 = 1
  sin : 0 ≤ S
  cos : 0 ≤ C
  start : 0 ≤ v
  stop : v ≤ R
  length : 0 ≤ L
  dist : L^2 = (v*C-d*X)^2+(v*S-d*Y)^2
  cost : L ≤ d-z-ρ+v*C

theorem Path.chord (p : Path R C S X Y d v z ρ L) :
    (R*C-d*X)^2+(R*S-d*Y)^2 = R^2+d^2-2*R*d*(X*C+Y*S) := by
  linear_combination R^2*p.unit+d^2*p.ray

theorem Path.rate (p : Path R C S X Y d v z ρ L) :
    (ρ+z)*(2*R-ρ-z) ≤ 2*d*(R*(1+X*C+Y*S)-ρ-z) := by
  have cp : C ≤ 1 := by nlinarith only [p.unit,sq_nonneg S]
  have u : (v*C-d*X)*C+(v*S-d*Y)*S ≤ L := by
    apply le_of_sq_le_sq _ p.length
    linarith only [sq_nonneg ((v*C-d*X)*S-(v*S-d*Y)*C),p.dist,
      congrArg (fun h => ((v*C-d*X)^2+(v*S-d*Y)^2)*h) p.unit]
  have q : (R*C-d*X)^2+(R*S-d*Y)^2 ≤ (L+(R-v))^2 := by
    linarith only [mul_le_mul_of_nonneg_left u (sub_nonneg.mpr p.stop),p.dist,
      congrArg (fun h => (R-v)^2*h) p.unit]
  have h : L+(R-v) ≤ d-z-ρ+R := by
    linarith only [p.cost,mul_le_mul_of_nonneg_left cp p.start]
  have l := q.trans (pow_le_pow_left₀ (add_nonneg p.length (sub_nonneg.mpr p.stop)) h 2)
  rw [p.chord] at l
  linarith only [l]

theorem Path.steep (p : Path R C S X Y d v z ρ L) (high : R*S ≤ d*Y) :
    R^2-(R*C-ρ-z)^2 ≤ 2*d*(R*C-ρ-z+R*(X*C+Y*S)) := by
  have x : v*C-d*X ≤ L := by
    apply le_of_sq_le_sq _ p.length
    linarith only [p.dist,sq_nonneg (v*S-d*Y)]
  have y : (R*S-d*Y)^2 ≤ (v*S-d*Y)^2 := by
    rw [← neg_sq,← neg_sq (v*S-d*Y)]
    apply pow_le_pow_left₀ (by linarith only [high]) _
    linarith only [mul_le_mul_of_nonneg_right p.stop p.sin]
  have inc := mul_nonneg (sub_nonneg.mpr p.stop) p.cos
  have q : (R*C-d*X)^2+(R*S-d*Y)^2 ≤ (L+(R-v)*C)^2 := by
    linarith only [p.dist,y,mul_le_mul_of_nonneg_right x inc]
  have h : L+(R-v)*C ≤ d-z-ρ+R*C := by linarith only [p.cost]
  have l := q.trans (pow_le_pow_left₀ (add_nonneg p.length inc) h 2)
  rw [p.chord] at l
  linarith only [l]

theorem height (dp : 0 ≤ d) (rs : 0 ≤ R*S) (hp : 0 < ρ+z) (rate : ρ+z ≤ d*b)
    (h : R*S*b ≤ Y*(ρ+z)) : R*S ≤ d*Y := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_left h dp,mul_le_mul_of_nonneg_left rate rs]

def Check (s U ρ b z : ℝ) := 2*(s*U-z)*(ρ+z)-(s^2-z^2)*b

theorem endpoints (hb : b ≤ 1) (hl : l ≤ z) (hu : z ≤ u)
    (gl : 0 ≤ Check s U ρ b l) (gu : 0 ≤ Check s U ρ b u) : 0 ≤ Check s U ρ b z := by
  rcases (hl.trans hu).eq_or_lt with e|e
  · rwa [show z = l by linarith only [hl,hu,e]]
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr e)
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    (mul_nonneg (sub_pos.mpr e).le (show 0 ≤ 2-b by linarith only [hb]))
  unfold Check at *
  linarith only [h,mul_nonneg (sub_nonneg.mpr hu) gl,mul_nonneg (sub_nonneg.mpr hl) gu]

theorem lower_test (hb : b ≤ 1) (hl : l ≤ z) (g : (D+l)*b ≤ ρ+l)
    (bp : 0 < b) (rate : ρ+z ≤ d*b) : D+z ≤ d := by
  apply le_of_mul_le_mul_right _ bp
  linarith only [g,rate,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl)]

#print axioms Path.rate
#print axioms Path.steep
#print axioms endpoints
end Piercing.Prune

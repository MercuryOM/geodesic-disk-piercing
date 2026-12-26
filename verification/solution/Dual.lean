import Data
import LowerArithmetic
namespace Piercing

private theorem hit_power (d : Disc) (p : Plane) (h : d.hit p) :
    (p 0)^2 + (p 1)^2 - 2*p 0*d.x - 2*p 1*d.y + d.q ≤ 0 := by
  have hh := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_comm, dist_sq] at hh
  unfold Disc.q
  push_cast
  exact power_bound _ _ _ _ _ hh

/-- An integer certificate of strictly positive weighted power everywhere. -/
theorem dual_sound (d e f : Disc) (i j k : ℕ) (cert : dual d e f i j k = true)
    {p : Plane} (hd : d.hit p) (he : e.hit p) (hf : f.hit p) : False := by
  unfold dual at cert
  replace cert := of_decide_eq_true cert
  have hc : ((i:ℝ)*d.x + j*e.x + k*f.x)^2 + ((i:ℝ)*d.y + j*e.y + k*f.y)^2 <
      ((i:ℝ)+j+k)*(i*(d.q:ℝ) + j*(e.q:ℝ) + k*(f.q:ℝ)) := by exact_mod_cast cert
  apply strict_power (p 0) (p 1) _ _ _ _ (by positivity) hc
  have h1 := mul_le_mul_of_nonneg_left (hit_power d p hd) (Nat.cast_nonneg (α := ℝ) i)
  have h2 := mul_le_mul_of_nonneg_left (hit_power e p he) (Nat.cast_nonneg (α := ℝ) j)
  have h3 := mul_le_mul_of_nonneg_left (hit_power f p hf) (Nat.cast_nonneg (α := ℝ) k)
  linarith only [h1,h2,h3]

#print axioms dual_sound
end Piercing

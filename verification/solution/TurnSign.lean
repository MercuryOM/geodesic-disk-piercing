import GapScalar
namespace Piercing.Mid
variable {x v e : Plane}
theorem turn_sign (f : InFan x v e) : det2 e x*det2 e v ≤ 0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := f
  rw [det_flip _ x,det_flip _ v,det_mix,det_mix,det_same,det_same,det_flip v x]
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (det2 x v))]

end Piercing.Mid

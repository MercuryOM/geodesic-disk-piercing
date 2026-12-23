import Intermediate
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Long
variable {s t m R r D : ℝ} {q o p z e : Plane}

def F (s t m R r : ℝ) := s*(m*(2*r-m)-t*(s-t))+(s-t)*(R^2-r^2)

theorem quad_far (ht : 0 < t) (hs : t ≤ s) (hR : s ≤ R)
    (hm : 0 ≤ m) (hr : r ≤ R) (hl : R-t+m ≤ r)
    (h : t*(s-t) ≤ m*(2*R-m)) : 0 ≤ F s t m R r := by
  let l := R-t+m
  have a : 0 ≤ F s t m R R := by
    unfold F
    linarith only [mul_nonneg (ht.trans_le hs).le (sub_nonneg.mpr h)]
  have b : 0 ≤ F s t m R l := by
    have e : F s t m R l = t*(s-t+m)*(2*R-s-t+m) := by unfold F l;ring
    rw [e]
    exact mul_nonneg (mul_nonneg ht.le (by linarith)) (by linarith)
  change l ≤ r at hl
  rcases (hl.trans hr).eq_or_lt with eq|lt
  · rwa [show r = R from hr.antisymm (eq ▸ hl)]
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr lt)
  have lo := sub_nonneg.mpr hl
  have hi := sub_nonneg.mpr hr
  have g := mul_nonneg (mul_nonneg lo hi)
    (mul_nonneg (sub_pos.mpr lt).le (sub_nonneg.mpr hs))
  have A := mul_nonneg lo a
  have B := mul_nonneg hi b
  unfold F at A B ⊢
  linarith only [g,A,B]

theorem quad_near (ht : 0 < t) (hs : t ≤ s)
    (hr : 0 ≤ r) (hd : r ≤ R) (h : t*(s-t) ≤ m*(2*r-m)) :
    0 ≤ F s t m R r := by
  unfold F
  exact add_nonneg (mul_nonneg (ht.trans_le hs).le (sub_nonneg.mpr h))
    (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr (pow_le_pow_left₀ hr hd 2)))

theorem radial_identity (he : ‖e‖ = 1) (hq : q-o = t • e) (hp : p-o = s • e) :
    s*dist q z^2 = t*dist p z^2+(s-t)*dist o z^2-s*t*(s-t) := by
  rw [← dist_sub_right q z o,← dist_sub_right p z o,hq,hp,dist_comm o z,
    dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_sq_real (t • e),norm_sub_sq_real (s • e),
    Grid.norm_axis he,Grid.norm_axis he,real_inner_smul_left,real_inner_smul_left]
  ring

theorem via_chord (he : ‖e‖ = 1) (hq : q-o = t • e) (hp : p-o = s • e)
    (ht : 0 < t) (hs : t ≤ s) (hm : 0 ≤ m)
    (h : dist q z ≤ r-m) (d : 0 ≤ F s t m (dist o z) r) :
    dist p z ≤ r := by
  have hr : 0 ≤ r := by linarith only [h,dist_nonneg (x := q) (y := z),hm]
  apply le_of_sq_le_sq _ hr
  apply le_of_mul_le_mul_left _ ht
  unfold F at d
  linarith only [d,radial_identity he hq hp (z := z),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) (ht.trans_le hs).le]

end Piercing.Long


import Routes
import LongPath
import Scalar
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {k d' t z U Y l : ℝ}

theorem narrow_F (hk : 1/4 ≤ k) (hu : k < 1/3) (hd : 0 < d') (hz : 0 < z)
    (ht : 0 < t) (h : 1+z ≤ t*(U-k)) (h' : (1+k)*t+1 < 1/k)
    (miss : 1+2*k^2*l*z-k^2*z^2 > 2*k*l*U) (cut : l = min d' (1/k))
    (hy : 0 ≤ Y) (unit : U^2+Y^2=1)
    (proj : 1+z ≤ d'*(1-k*U-Real.sqrt (1-k^2)*Y)) :
    d' < 1/k ∧ 0.956 < U ∧ Y < 0.292 ∧ d'/(1+z) < 2.093 := by
  have kp : 0 < k := by linarith
  obtain ⟨up,ex⟩ := limitK k U z hk hu hz (floorK k t U z hk hu ht hz h h')
  have lt : d' < 1/k := by
    by_contra! hn
    rw [cut,min_eq_right hn] at miss
    have a : k*(1/k) = 1 := by field_simp
    linarith only [miss,ex,congrArg (fun b => 2*k*b*z) a,congrArg (fun b => 2*b*U) a]
  rw [cut,min_eq_left lt.le] at miss
  have kd : k*d' < 1 := by rw [mul_comm]; exact (lt_div_iff₀ kp).mp lt
  have cmp : 2*k*d'*U < 1+z := by
    have a : 2*k*(k*d') ≤ 1 := by nlinarith
    linarith only [miss,mul_le_mul_of_nonneg_right a hz.le,sq_nonneg (k*z)]
  obtain ⟨a,b⟩ := capD _ _ _ _ _ _ hk hd hz cmp proj
  have lo := decreaseK k U Y _ _ hk hu up hy (by nlinarith [sq_nonneg U])
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sq_sqrt (by nlinarith : 0 ≤ 1-k^2))
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15/16))
  obtain ⟨ys,us⟩ := capY _ _ _ up hy unit (Real.sqrt_nonneg _)
    (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 15/16)) (lo.trans_lt a)
  exact ⟨lt,us,ys,b us⟩

variable {P : Set Plane} {o c b u v e : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s : ℝ}

theorem axis_cross (H : Sweep P o c b u v r s F f)
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hz : d P o c - r ≤ ρ) (hs : d P o b - s = ρ)
    (hne : det2 u v ≠ 0) (he : ‖e‖ = 1) (fan : InFan u v e)
    (dk : -⟪v,e⟫ = k) (kp : 0 < k) (ball : closedBall o B ⊆ P) (bd : ρ/k ≤ B)
    (miss : o+(ρ/k) • e ∉ geoDisk P c r) :
    ∃ t : ℝ, 0 < t ∧ 1+(d P o c-r)/ρ ≤ t*(⟪u,e⟫-k) ∧ (1+k)*t+1 < 1/k := by
  obtain ⟨q,hq,a,ha,hv,eq,es⟩ := H.closed_crossing hne he fan
  have L := H.radial.project H.region H.base H.left hq H.unitU H.dirU
  have R := H.radial.project H.region H.base H.right hq H.unitV H.dirV
  rw [H.radial.direct hq hv,eq,real_inner_smul_right] at L R
  have up : d P c q ≤ r-ρ-k*a := by
    rw [← dk];linarith only [R,hs,es,H.meet]
  have ep := add_sub_cancel_left o ((ρ/k) • e)
  have bp := div_pos hρ kp
  have lt : a < ρ/k := by
    by_contra! hn
    apply miss
    apply large_crossing_hit H.region H.left H.base hq hv eq ep bp hn hr
      (show d P o c-r = d P c o-r by rw [d_symm])
    have h1 := sub_nonneg.mpr ((one_le_div bp).mpr hn)
    have h2 : ρ*(a/(ρ/k)-1) = a*k-ρ := by field_simp
    linarith only [up,h2,mul_le_mul_of_nonneg_right hz h1,hρ]
  have vis := chord ball (show dist o o ≤ B by rw [dist_self];exact bp.le.trans bd)
    (show dist o (o+(ρ/k) • e) ≤ B by rw [ray_dist o e bp.le,he,mul_one];exact bd)
  have x := small_miss H.region H.left vis he eq ep ha.le lt.le hr up miss
  refine ⟨a/ρ,div_pos ha hρ,?_,?_⟩
  · field_simp
    linarith only [L,up]
  field_simp
  have lx := (lt_div_iff₀ kp).mp (show (1+k)*a+ρ < ρ/k by linarith)
  linarith

#print axioms narrow_F
#print axioms axis_cross
end Piercing.Simplified

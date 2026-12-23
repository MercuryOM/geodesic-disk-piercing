import Detour
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a u e : Plane} {F : Plane → Plane}
  {r s ρ k B : ℝ}

theorem OffAxis.narrow_angle (off : OffAxis P o a u e r ρ k s) (hk : 1/4 ≤ k)
    (hs : s ≤ 4*ρ) (hρ : 0 < ρ) (hz : 0 < d P o a-r)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hd : d P o a ≤ 3.4*ρ) :
    44/51 ≤ ⟪u,e⟫ := by
  obtain ⟨t,ht,_,hts,hp,hn⟩ := off.crossing
  have kt := mul_le_mul_of_nonneg_right hk ht.le
  have ht' : t ≤ 2.4*ρ := by linarith only [kt,hts,hs]
  have h1 : dist (d P o a • u) (t • e) ≤ d P o a-ρ-t/4 := by
    linarith only [hn,hz,kt]
  have h2 := pow_le_pow_left₀ dist_nonneg h1 2
  rw [dist_eq_norm,norm_sub_sq_real,Grid.norm_axis hu,Grid.norm_axis he,
    real_inner_smul_left,real_inner_smul_right] at h2
  have h3 : 0 ≤ t*⟪u,e⟫-ρ-t/4 := by linarith only [hp,hz,kt]
  have h4 := mul_le_mul_of_nonneg_right hd h3
  have h5 := mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 29/12*ρ-15/16*t by linarith)
  by_contra! h
  linarith only [h2,h4,h5,mul_lt_mul_of_pos_left h (mul_pos hρ ht)]

theorem OffAxis.narrow (off : OffAxis P o a u e r ρ k s) (hk : 1/4 ≤ k)
    (hk1 : k ≤ 0.294) (hs : s*k = ρ) (hρ : 0 < ρ)
    (hz : 0 < d P o a-r) (hz1 : d P o a-r ≤ ρ)
    (hF : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    (ha : a ∈ P) (hdir : F a = d P o a • u) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (cl : Clearance P o ρ B) (hb : 3.4*ρ ≤ B) (hr : ρ ≤ r)
    (vis : Visible P o (o+s • e)) :
    d P o a < 3.4*ρ ∧ 44/51 ≤ ⟪u,e⟫ ∧
      (3.4*⟪u,e⟫-0.6)*d P o a < 5.6*(ρ+(d P o a-r)) := by
  have hk0 : 0 < k := by linarith
  have hs0 : 0 < s := pos_of_mul_pos_left (hs.trans_gt hρ) hk0.le
  have hs1 : 3.4*ρ ≤ s := by linarith only [hs,hs0,mul_le_mul_of_nonneg_left hk1 hs0.le]
  have hs2 : s ≤ 4*ρ := by linarith only [hs,mul_le_mul_of_nonneg_left hk hs0.le]
  have pos : 0 < ρ*⟪u,e⟫ := pos_of_mul_pos_right (a := 1-k) (by
    rw [← mul_assoc]
    have h := off.angle
    linarith only [h,mul_pos hk0 hρ,mul_pos (mul_pos hk0 (by linarith : 0 < 1+k)) hz])
      (by linarith)
  have hk2 := mul_le_mul hk (show 1+1/4 ≤ 1+k by linarith) (by norm_num) hk0.le
  have low : 2/3*ρ + 5/12*(d P o a-r) < ρ*⟪u,e⟫ := by
    linarith only [off.angle,mul_le_mul_of_nonneg_right hk pos.le,
      mul_le_mul_of_nonneg_right hk hρ.le,mul_le_mul_of_nonneg_right hk2 hz.le]
  have h0 (b : ℝ) := hF.detour_miss (b := b) (r := r) hp ho ha hdir hu he cl vis hs0
    (by positivity : 0 ≤ 3.4*ρ) hs1 hb
  have hd : d P o a < 3.4*ρ := by
    by_contra! hn
    have h := h0 (3.4*ρ) (by positivity) hb hn (hρ.le.trans hr) (by linarith)
      (by linarith) off.missed
    linarith only [h,mul_lt_mul_of_pos_left low hρ,mul_pos hρ hz,
      sq_nonneg (d P o a-r),sq_nonneg ρ]
  have h := h0 (d P o a) (show 0 < d P o a by linarith) (hd.le.trans hb) le_rfl
    (hρ.le.trans hr) (by linarith) (by linarith) off.missed
  refine ⟨hd,off.narrow_angle hk hs2 hρ hz hu he hd.le,?_⟩
  apply lt_of_mul_lt_mul_left _ hρ.le
  linarith only [h,mul_lt_mul_of_pos_right hd hz,sq_nonneg (d P o a-r),mul_pos hρ hz]

#print axioms OffAxis.narrow
end Piercing


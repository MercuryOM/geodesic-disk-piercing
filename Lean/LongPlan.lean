import MidNear
open Set
namespace Piercing.Long
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B c : ℝ} {F : Plane → Plane} {u v w : Plane}

theorem plan (S : Supported P C R o ρ B F u v w) (hk : gapK u v < 0.13)
    (hb : B < 4*ρ) (hc : B*c = ρ) : Mid.PlanGap P o u v ρ c (-c) := by
  have H := S.minimum.directions S.radial
  have hu := H.units _ S.first
  have hv := H.units _ S.second
  have hi : gapK u v < 1/3 := by linarith
  obtain ⟨h0,dot,det⟩ := gap_values hu hv S.surrounds.1 hi
  let k := gapK u v
  let y := Real.sqrt (1-k^2)
  let t := Real.sqrt (1-c^2)
  have hp := S.minimum.positive
  have hB := hp.trans S.clearance.strict
  have c0 : 1/4 < c := by
    apply lt_of_mul_lt_mul_left _ hB.le
    linarith only [hc,hb]
  have c1 : c < 1 := by
    apply lt_of_mul_lt_mul_left _ hB.le
    linarith only [hc,S.clearance.strict]
  have cp : 0 < c := by linarith
  have hy : 0 < 1-k^2 := by unfold k;nlinarith only [h0,hk]
  have yl : 0 < y := Real.sqrt_pos.mpr hy
  have ys : y^2 = 1-k^2 := Real.sq_sqrt hy.le
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ts : t^2 = 1-c^2 := Real.sq_sqrt (by nlinarith only [cp,c1])
  have hct : c^2+t^2 = 1 := by linarith
  have kn : 0 < k := h0
  have ku : k < 0.13 := hk
  have y1 : y < 1 := by nlinarith only [ys,kn]
  have y0 : 0.9 ≤ y := by nlinarith only [ys,kn,ku,yl]
  have t1 : t ≤ 1 := by nlinarith only [ts,sq_nonneg c]
  have far : c*(1-2*k^2)-t*(2*k*y) ≤ -(-c) := by
    linarith only [mul_nonneg ht (mul_pos kn yl).le,mul_nonneg cp.le (sq_nonneg k)]
  have xp : 0 < c*y-t*k := by
    linarith only [mul_le_mul c0.le y0 (by norm_num) cp.le,
      mul_le_mul_of_nonneg_right t1 kn.le,ku]
  have less : c*y-t*k < c := by
    linarith only [mul_lt_mul_of_pos_left y1 cp,mul_nonneg ht kn.le]
  have L := le_refl |2*(c*y-t*k)|
  obtain ⟨e,A⟩ := Mid.build_wing hu hv (σ := 1) (by rw [one_mul];exact det) dot
    (.inl rfl) h0 hi yl ys cp ht hct far L
  obtain ⟨f,D⟩ := Mid.build_wing hv hu (σ := -1) (by rw [det_flip,neg_one_mul,det])
    (by rw [real_inner_comm];exact dot) (.inr rfl) h0 hi yl ys cp ht hct far L
  apply Mid.near S A D cp (by linarith) c1.le
  · rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) xp)]
    linarith only [mul_lt_mul_of_pos_left less hB,hc]
  linarith only [mul_lt_mul_of_pos_left hk hB,hb,hp]

#print axioms plan
end Piercing.Long

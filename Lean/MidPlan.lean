import MidNear
import MidScalar
open Set
namespace Piercing.Mid
variable {l r H c t m p a ε b k : ℝ}

theorem Test.numerics (T : Test l r H c t m p a ε b) (hk : 0.13 ≤ k) (hk1 : k < 1/4) :
    let y := Real.sqrt (1-k^2)
    let s := Real.sqrt (1-c^2)
    c*(1-2*k^2)-s*(2*k*y) ≤ -m ∧ 0 < c*y-s*k ∧ r*(c*y-s*k) < 1 := by
  let y := Real.sqrt (1-k^2)
  let s := Real.sqrt (1-c^2)
  have hp : 0 < k := by linarith
  have hy : y^2=1-k^2 := Real.sq_sqrt (by nlinarith)
  have y0 : 0 ≤ y := Real.sqrt_nonneg _
  have hs : s^2=1-c^2 := Real.sq_sqrt (by nlinarith only [T.pos,T.top])
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have st : t ≤ s := by nlinarith only [hs,s0,T.root]
  have su : s ≤ 1 := by nlinarith only [hs,sq_nonneg c]
  have lo : 0.9 ≤ y := by nlinarith only [hy,y0,hp,hk1]
  have hi : y ≤ 0.991514 := by nlinarith only [hy,hk]
  have kk : 0.13^2 ≤ k^2 := pow_le_pow_left₀ (by norm_num) hk 2
  have ky : 0.13*0.991513 ≤ k*y := by
    apply le_of_sq_le_sq _ (mul_nonneg hp.le y0)
    rw [mul_pow k,hy]
    have h : 0 ≤ 1-k^2-0.13^2 := by nlinarith only [hk,hk1]
    linarith only [mul_nonneg (sub_nonneg.mpr kk) h]
  change c*(1-2*k^2)-s*(2*k*y) ≤ -m ∧ 0 < c*y-s*k ∧ r*(c*y-s*k) < 1
  refine ⟨?_,?_,?_⟩
  · linarith only [T.wing,mul_le_mul st ky (by norm_num) s0,
      mul_le_mul_of_nonneg_left kk T.pos.le]
  · linarith only [mul_le_mul T.width lo (by norm_num) T.pos.le,
      mul_le_mul_of_nonneg_right su hp.le,hk1]
  apply lt_of_le_of_lt _ T.reach
  exact mul_le_mul_of_nonneg_left (sub_le_sub (mul_le_mul_of_nonneg_left hi T.pos.le)
    (mul_le_mul st hk (by norm_num) s0)) T.hi.le

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane}

theorem Test.plan (T : Test l r H c t m p a ε b)
    (S : Supported P C R o ρ B F u v w)
    (hk : 0.13 ≤ gapK u v) (hk1 : gapK u v < 1/4)
    (B1 : B ≤ r*ρ) (close : B < 4*ρ) : PlanGap P o u v ρ c m := by
  have hF := S.minimum.directions S.radial
  have hu := hF.units _ S.first
  have hv := hF.units _ S.second
  have hi : gapK u v < 1/3 := by linarith
  obtain ⟨h0,dot,det⟩ := gap_values hu hv S.surrounds.1 hi
  have hy := show 0 < 1-(gapK u v)^2 by nlinarith only [h0,hi]
  have yl := Real.sqrt_pos.mpr hy
  have ys := Real.sq_sqrt hy.le
  have hc : 1-c^2 ≥ 0 := by nlinarith only [T.pos,T.top]
  have ht := Real.sqrt_nonneg (1-c^2)
  have hct : c^2+Real.sqrt (1-c^2)^2 = 1 := by rw [Real.sq_sqrt hc];ring
  obtain ⟨far,xp,reach⟩ := T.numerics hk hk1
  have L := le_refl |2*(c*Real.sqrt (1-(gapK u v)^2)-Real.sqrt (1-c^2)*gapK u v)|
  obtain ⟨e,A⟩ := build_wing hu hv (σ := 1) (by rw [one_mul];exact det) dot
    (.inl rfl) h0 hi yl ys T.pos ht hct far L
  obtain ⟨f,D⟩ := build_wing hv hu (σ := -1) (by rw [det_flip,neg_one_mul,det])
    (by rw [real_inner_comm];exact dot) (.inr rfl) h0 hi yl ys T.pos ht hct far L
  apply near S A D T.pos T.both T.top.le
  · rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) xp)]
    linarith only [mul_lt_mul_of_pos_right reach S.minimum.positive,
      mul_le_mul_of_nonneg_right B1 xp.le]
  linarith only [close,mul_lt_mul_of_pos_left hk1 (S.minimum.positive.trans S.clearance.strict)]

#print axioms Test.plan
end Piercing.Mid

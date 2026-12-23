import WingBuild
open Set
open scoped RealInnerProductSpace
namespace Piercing
noncomputable section

def KTest (k r : ℝ) := ∃ c t : ℝ,
    1/2 ≤ c ∧ c ≤ 1 ∧ 0 ≤ t ∧ c^2+t^2 = 1 ∧
    c*(1-2*k^2)-t*(2*k*Real.sqrt (1-k^2)) ≤ 2*c-1 ∧
    r*|c*Real.sqrt (1-k^2)-t*k| ≤ 1

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B r : ℝ} {F : Plane → Plane} {u v w : Plane}

theorem gap_values (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : 0 < det2 u v)
    (hk1 : gapK u v < 1/3) :
    0 < gapK u v ∧ ⟪u,v⟫ = 2*(gapK u v)^2-1 ∧
    det2 u v = 2*gapK u v*Real.sqrt (1-(gapK u v)^2) := by
  have dot : ⟪u,v⟫ = 2*(gapK u v)^2-1 := by
    have h := norm_add_sq_real u v
    rw [hu,hv] at h
    unfold gapK
    linarith only [h]
  have h := unit_lagrange hu hv
  rw [det_flip,neg_sq,dot] at h
  have hk : 0 < gapK u v := by
    have hn : 0 ≤ gapK u v := by unfold gapK;positivity
    refine hn.lt_of_ne ?_
    intro he
    rw [← he] at h
    nlinarith only [h,hd]
  refine ⟨hk,dot,?_⟩
  have hsq := Real.sq_sqrt (show 0 ≤ 1-(gapK u v)^2 by nlinarith only [hk,hk1])
  apply (sq_eq_sq₀ hd.le (by positivity)).mp
  rw [mul_pow,hsq]
  linarith only [h]

theorem Supported.test (s : Supported P C R o ρ B F u v w)
    (hk1 : gapK u v < 1/3) (test : KTest (gapK u v) r)
    (hl : B < r*ρ) (hk : B*gapK u v < ρ) : GapPoint P C R o F u v := by
  obtain ⟨c,t,hc,hc1,ht,hct,hfar,hL⟩ := test
  have H := s.minimum.directions s.radial
  have hu := H.units _ s.first
  have hv := H.units _ s.second
  have hd := s.surrounds.1
  obtain ⟨h0,dot,det⟩ := gap_values hu hv hd hk1
  let y := Real.sqrt (1-(gapK u v)^2)
  have hy := show 0 < 1-(gapK u v)^2 by nlinarith only [h0,hk1]
  have yl := Real.sqrt_pos.mpr hy
  have ys := Real.sq_sqrt hy.le
  let L := |2*(c*y-t*gapK u v)|
  have hc0 : 0 < c := by linarith
  obtain ⟨e,a⟩ := build_wing hu hv (σ := 1) (by rw [one_mul];exact det) dot
    (.inl rfl) h0 hk1 yl ys hc0 ht hct hfar (le_refl L)
  obtain ⟨f,b⟩ := build_wing hv hu (σ := -1) (by rw [det_flip,neg_one_mul,det])
    (by rw [real_inner_comm];exact dot) (.inr rfl) h0 hk1 yl ys hc0 ht hct hfar (le_refl L)
  apply s.near a b (by linarith) hc1 _ hk
  have hp := s.minimum.positive
  by_cases h : |c*y-t*gapK u v| = 0
  · unfold L
    rw [abs_mul,h];linarith
  have h1 := mul_lt_mul_of_pos_right hl (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h))
  change r*|c*y-t*gapK u v| ≤ 1 at hL
  unfold L
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [h1,mul_le_mul_of_nonneg_right hL hp.le]

#print axioms Supported.test
end
end Piercing

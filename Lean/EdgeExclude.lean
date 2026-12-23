import EdgeHit
import LongReference
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B Z D l : ℝ} {F : Plane → Plane} {u v w x j : Plane} {i : ι}

theorem radius_big (s : Hard P C R o ρ B F u v w i x) (h : 3*ρ ≤ B)
    (a : ι) (hz : 0 < d P o (C a)-R a) : 1.25*ρ ≤ R a := by
  have hr := s.supported.minimum.radii a
  have hp := s.supported.minimum.positive
  have hd : 0 < d P o (C a) := by linarith
  have b : 0.205 < Grid.hstar P o (C i) (R i) ρ :=
    lt_of_not_ge (fun he => s.off_table (.inr (.inr (.inl ⟨h,he⟩))))
  have hm := s.ref.min a (sub_pos.mp hz)
  rw [Grid.ratio_eq,Grid.ratio_eq] at hm
  have hh := b.trans_le (le_of_mul_le_mul_left hm Grid.base_pos)
  rw [Grid.hstar,lt_div_iff₀ hd] at hh
  linarith

theorem strict_cut (s : Hard P C R o ρ B F u v w i x) (hk : gapK u v < 0.13)
    (hj : ‖j‖ = 1) (cut : CutRay P o j Z) (z0 : B < Z)
    (hu : Z < 4*ρ) (hl : 0 < l) (hb : l ≤ B) (eq : l^2 = ρ*Z)
    (hR : ∀ a, 0 < d P o (C a)-R a → D ≤ R a)
    (hD : D ≤ B) (test : Test ρ l l Z D) :
    0 < det2 j u ∧ 0 < det2 v j := by
  have S := s.supported
  have g := S.minimum
  have H := g.directions S.radial
  have hd := S.surrounds.1
  have hp := g.positive
  have z1 := S.clearance.strict.trans z0
  obtain ⟨k0,dot,det⟩ := gap_values (H.units _ S.first) (H.units _ S.second) hd s.small
  have side1 : ¬ InFan (-u) v j := fun hf => s.failed (side_hit g S.radial S.clearance
    S.first S.second k0 hk dot (σ := 1) (by rw [one_mul];exact det)
    (.inl rfl) hj cut hf hl hb z1.le hu.le eq hR hD test)
  have side2 : ¬ InFan (-v) u j := by
    intro hf
    have kv : gapK v u = gapK u v := by unfold gapK;rw [add_comm]
    have gp := side_hit g S.radial S.clearance S.second S.first (σ := -1)
      (by rwa [kv]) (by rwa [kv]) (by rw [kv,real_inner_comm];exact dot)
      (by rw [kv,det_flip,neg_one_mul,det]) (.inr rfl) hj cut hf hl hb z1.le hu.le eq hR hD test
    obtain ⟨p,hm,f⟩ := gp
    exact s.failed ⟨p,hm,fun i y hz hy ey fy => f i y hz hy ey fy.swap⟩
  have lower : ¬ InFan u v j := by
    intro hf
    have hnorm := norm_pos_iff.mpr (H.nonopp _ S.first _ S.second)
    let L := 2*ρ/‖u+v‖
    have hL : 4*ρ ≤ L := by
      apply (le_div_iff₀ hnorm).mpr
      unfold gapK at hk
      linarith only [mul_lt_mul_of_pos_right hk hp,hp]
    have hf' := (g.closed_fan S.radial S.first S.second hd).2
    have h0 : 0 < L := (hp.trans z1).trans (hu.trans_le hL)
    have hv : Visible P o (o+L • j) := by
      have f0 : InFan u v (0:Plane) := by simpa using hf.smul (le_refl (0:ℝ))
      have e := hf'.see f0 (hf.smul h0.le) (by rw [norm_zero];exact h0.le)
        (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos h0,hj,mul_one])
      simpa only [add_zero] using e
    exact hu.not_ge (hL.trans (cut L h0 hv))
  have d1 : 0 < det2 v (-u) := by rw [dnegR,← det_flip];exact hd
  have d2 : 0 < det2 (-v) u := by rw [dnegL,← det_flip];exact hd
  rw [fan_iff hd,det_flip u j,det_flip j v] at lower
  have A : ¬ InFan v (-u) j := fun hf => side1 hf.swap
  rw [fan_iff d1,dnegR] at A
  rw [fan_iff d2,dnegL] at side2
  constructor
  · by_contra! a
    have b : 0 ≤ det2 v j := by
      by_contra! b
      exact lower ⟨by linarith,by linarith⟩
    exact A ⟨b,by linarith⟩
  by_contra! b
  have a : 0 ≤ det2 j u := by
    by_contra! a
    exact lower ⟨by linarith,by linarith⟩
  exact side2 ⟨by linarith,a⟩

#print axioms strict_cut
end Piercing.Long

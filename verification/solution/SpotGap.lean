import SpotHit
import ChooseFrame
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
open Piercing.Right
variable {P : Set Plane} {o m v j a b u e q : Plane} {F : Plane → Plane} {f : ℝ → Plane}
  {σ B ρ k r s t h R D l x y V W H S C : ℝ}

theorem crossing_scaled (G : Sweep P o a b u v r s F f) (hd : det2 u v ≠ 0)
    (he : ‖e‖ = 1) (hf : InFan u v e) (len : 0 < l) :
    ∃ q t, Passage P o q e (t*l) ∧ d P a q+d P b q = d P a b := by
  obtain ⟨q,mem,t,tp,vis,eq,sp⟩ := G.closed_crossing hd he hf
  refine ⟨q,t/l,?_,sp⟩
  rw [div_mul_cancel₀ _ len.ne']
  exact ⟨mem,he,tp,vis,eq⟩

theorem spot_gap {ι : Type} {c : ι → Plane} {radii : ι → ℝ} {u₁ v₁ w : Plane}
    (s : Supported P c radii o ρ B F u₁ v₁ w)
    (ax : (u₁ = -m ∧ v₁ = v) ∨ (u₁ = v ∧ v₁ = -m))
    (fr : Frame P o m v j σ B ρ k)
    (z : Spot R (X m j) (Y m σ j) ⟪v,j⟫ (X m v) (Y m σ v) D l x y)
    (kp : 0 < k) (kt : k < 1/3) (scale : R*ρ = B)
    (dp : 1 ≤ D) (db : D*ρ ≤ B)
    (near : ∀ i, target P c radii o F u₁ v₁ i → D*ρ ≤ radii i) :
    GapPoint P c radii o F u₁ v₁ := by
  have lp : 0 < l := by linarith [z.low]
  have p := s.minimum.positive
  have len := mul_pos lp p
  have xy : (x/l)^2+(y/l)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,z.len,div_self (by positivity)]
  obtain ⟨e,he,hx,hy⟩ := vector fr.hm fr.sign xy
  have xe : l*X m e = x := by rw [hx,mul_div_cancel₀ _ lp.ne']
  have ye : l*Y m σ e = y := by rw [hy,mul_div_cancel₀ _ lp.ne']
  have ep : 0 < Y m σ e := by rw [hy];exact div_pos z.yp lp
  have de : 0 < σ*det2 v e := by
    rw [det fr.hm,fr.east,fr.south]
    exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity))
      (hx.symm ▸ div_nonneg z.xl lp.le)).trans_lt (mul_pos (by nlinarith) ep))
  have dj : 0 < σ*det2 j e := by
    rw [det fr.hm]
    apply lt_of_mul_lt_mul_left _ lp.le
    rw [mul_zero]
    have a := z.order
    rw [← xe,← ye] at a
    linarith only [a]
  have fan : InFan (-m) v (-e) := by
    apply fan_oriented fr.sign
    · rw [dnegL,mul_neg,← Y,fr.south,neg_neg]
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith))
    · rw [dnegL,dnegR,neg_neg];exact ep.le
    rw [dnegL,← det_flip];exact de.le
  have m0 : -m ∈ activeSet P c radii o ρ F ∧ v ∈ activeSet P c radii o ρ F := by
    rcases ax with ⟨a,b⟩|⟨a,b⟩
    · rw [← a,← b];exact ⟨s.first,s.second⟩
    rw [← a,← b];exact ⟨s.second,s.first⟩
  obtain ⟨⟨i,hi⟩,⟨i',hi'⟩⟩ := m0
  refine ⟨o+(l*ρ) • e,s.clearance.inner ?_,?_⟩
  · rw [mem_closedBall,dist_comm,ray_dist _ _ len.le,he,mul_one]
    exact (mul_le_mul_of_nonneg_right z.high p.le).trans_eq scale
  intro k' g miss hg eg hf
  have dr := near k' ⟨sub_pos.mp miss,g,hg,eg,hf⟩
  have loss := s.minimum.bound k'
  rw [d_symm] at loss
  obtain ⟨f,G⟩ := hi.target_sweep s.minimum s.radial miss hg eg
  obtain ⟨f',G'⟩ := hi'.target_sweep s.minimum s.radial miss hg eg
  have alt : (det2 g (-m) ≠ 0 ∧ InFan g (-m) e) ∨ (det2 g v ≠ 0 ∧ InFan g v e) := by
    rcases ax with ⟨a,b⟩|⟨a,b⟩
    · have hd := s.surrounds.1
      rw [a,b] at hd hf
      exact guarded_choice hi.2.1 hi'.2.1 hg hd G.not_antipodal G'.not_antipodal hf fan
    have hd := s.surrounds.1
    rw [a,b] at hd hf
    exact (guarded_choice hi'.2.1 hi.2.1 hg hd G'.not_antipodal G.not_antipodal hf fan.swap).symm
  rcases alt with ⟨hd,hf⟩|⟨hd,hf⟩
  · obtain ⟨q,t,pass,eq⟩ := crossing_scaled G hd he hf len
    exact right_hit fr z xe ye s.clearance p scale dp dr db hi.1 miss loss G hf pass eq
  obtain ⟨q,t,pass,eq⟩ := crossing_scaled G' hd he hf len
  exact left_hit fr z xe ye s.clearance p scale dp dr db hi'.1 miss loss G' pass eq de dj

#print axioms spot_gap
end Piercing.Simplified

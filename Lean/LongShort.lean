import LongPlan
import QuadGuard
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B D : ℝ} {F : Plane → Plane} {u v w x : Plane} {j : ι}

def Size (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (F : Plane → Plane) (u v : Plane) (D : ℝ) :=
  ∀ i y, 0 < d P o (C i)-R i → ‖y‖ = 1 → F (C i) = d P o (C i) • y →
    InFan u v (-y) → D ≤ R i

theorem fill (S : Supported P C R o ρ B F u v w) (hk : gapK u v < 0.13)
    (hb : B < 4*ρ) (hd : D ≤ B) (hD : B^2 ≤ 2*ρ*D)
    (hr : Size P C R o F u v D) : GapPoint P C R o F u v := by
  have g := S.minimum
  have hp := g.positive
  have b0 := hp.trans S.clearance.strict
  let c := ρ/B
  have hc : 0 < c := div_pos hp b0
  have hc1 : c ≤ 1 := (div_le_one b0).mpr S.clearance.strict.le
  have eq : B*c = ρ := mul_div_cancel₀ _ b0.ne'
  have bound : B ≤ 2*c*D := by
    apply le_of_mul_le_mul_left _ b0
    linarith only [hD,congrArg (fun z => z*D) eq]
  obtain ⟨e,he,hf,hu,hv,gu,gv⟩ := plan S hk hb eq
  refine ⟨o+B • e,S.clearance.inner ?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos b0,he,mul_one]
  intro i y hz hy ey fy
  obtain ⟨j,hj⟩ := S.first
  obtain ⟨k,hk'⟩ := S.second
  obtain ⟨f,hf1⟩ := hj.target_sweep g S.radial hz hy ey
  obtain ⟨f',hf2⟩ := hk'.target_sweep g S.radial hz hy ey
  have hi := g.bound i
  rw [d_symm] at hi
  have hDr := hr i y hz hy ey fy
  rcases guarded_choice hj.2.1 hk'.2.1 hy S.surrounds.1 hf1.not_antipodal
    hf2.not_antipodal fy hf with a|a
  · exact guarded hf1 S.clearance hp (g.radii i) hi hj.1 a.1 he a.2 hc hc1
      eq hu gu hz bound hDr hd
  exact guarded hf2 S.clearance hp (g.radii i) hi hk'.1 a.1 he a.2 hc hc1
    eq hv gv hz bound hDr hd

theorem clearance (s : Hard P C R o ρ B F u v w j x) (hk : gapK u v < 0.13) :
    Real.sqrt 2*ρ < B := by
  have S := s.supported
  have hp := S.minimum.positive
  by_contra! hn
  have e := pow_le_pow_left₀ (hp.trans S.clearance.strict).le hn 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at e
  exact s.failed (fill S hk s.close S.clearance.strict.le (by linarith only [e])
    (fun i _ _ _ _ _ => S.minimum.radii i))

theorem short_radius (s : Hard P C R o ρ B F u v w j x)
    (hk : gapK u v < 0.13) (hb : B ≤ 2*ρ) :
    ∃ i y, 0 < d P o (C i)-R i ∧ ‖y‖ = 1 ∧ F (C i) = d P o (C i) • y ∧
      InFan u v (-y) ∧ 2*ρ*R i < B^2 := by
  have hp := s.supported.minimum.positive
  have h2 : 0 < 2*ρ := by positivity
  have b0 := hp.trans s.supported.clearance.strict
  by_contra! hn
  apply s.failed
  apply fill s.supported hk s.close (D := B^2/(2*ρ))
  · rw [div_le_iff₀ h2]
    linarith only [mul_le_mul_of_nonneg_left hb b0.le]
  · rw [mul_div_cancel₀ _ h2.ne']
  intro i y hz hy ey fy
  rw [div_le_iff₀ h2,mul_comm]
  exact hn i y hz hy ey fy

#print axioms fill
#print axioms clearance
#print axioms short_radius
end Piercing.Long

import MidAngle
import MidPlan
open Set
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {l r H c t m p a ε b : ℝ}
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w x e : Plane} {i j : ι}

theorem Test.chord (T : Test l r H c t m p a ε b)
    (S : Supported P C R o ρ B F u v w) (low : l*ρ ≤ B)
    (hi : F (C i) = d P o (C i) • x) (hx : ‖x‖ = 1) (he : ‖e‖ = 1)
    (hz : 0 < d P o (C i)-R i)
    (ang : a+p*((d P o (C i)-R i)/ρ) ≤ ⟪x,e⟫)
    (rat : H ≤ Grid.hstar P o (C i) (R i) ρ)
    (pr : m*⟪x,e⟫ + Real.sqrt (1-m^2)*Real.sqrt (1-⟪x,e⟫^2) ≤ Grid.hstar P o (C i) (R i) ρ) :
    o+(ρ/c) • e ∈ geoDisk P (C i) (R i) := by
  let z := (d P o (C i)-R i)/ρ
  have g := S.minimum
  have hp := g.positive
  have hρ := hp.trans S.clearance.strict
  have hd : 0 < d P o (C i) := by linarith only [hz,g.radii i,hp]
  have hc := T.pos
  have ez : z*ρ = d P o (C i)-R i := div_mul_cancel₀ _ hp.ne'
  have hz' : 0 < z := div_pos hz hp
  have hg := g.bound i
  rw [d_symm] at hg
  have hB : ρ/c ≤ B := by
    rw [div_le_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_right low hc.le,mul_le_mul_of_nonneg_right T.size hp.le]
  by_contra miss
  have chord := S.radial.ball_miss g.region g.origin (g.centers i) hi hx he S.clearance
    (div_pos hp hc).le hB (lt_min hρ hd) (min_le_left _ _) (min_le_right _ _)
    (hp.le.trans (g.radii i)) (le_min (hg.trans S.clearance.strict.le)
      (by linarith only [g.radii i,hp])) miss
  have h : 2*min B (d P o (C i))*c*(⟪x,e⟫-c*z) < ρ := by

    rw [← ez] at chord
    field_simp at chord
    linarith only [chord,mul_nonneg hp.le (sq_nonneg (c*z))]
  have ha : a ≤ ⟪x,e⟫-c*z := by
    change a+p*z ≤ _ at ang
    linarith only [ang,mul_le_mul_of_nonneg_right T.steep.le hz'.le]
  rcases le_total B (d P o (C i)) with le|le
  · rw [min_eq_left le] at h
    linarith only [h,mul_le_mul_of_nonneg_left ha (mul_pos hρ hc).le,
      mul_le_mul_of_nonneg_right low (mul_pos hc T.start).le,
      mul_le_mul_of_nonneg_right T.far hp.le]
  rw [min_eq_right le] at h
  have hu := real_inner_le_norm x e
  rw [hx,he,mul_one] at hu
  have ok := T.sufficient hz'.le ang hu rat pr
  have es : Grid.hstar P o (C i) (R i) ρ*d P o (C i) = R i-ρ := div_mul_cancel₀ _ hd.ne'
  linarith only [mul_le_mul_of_nonneg_right ok hd.le,es,ez,
    mul_lt_mul_of_pos_right h (by linarith : 0 < 1+z)]

#print axioms Test.chord
end Piercing.Mid


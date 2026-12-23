import LowSound
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Low
open Grid (base base_pos)
open Long (Gate edge)
open Fix (X Y)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H σ q : ℝ} {F : Plane → Plane} {u v w a z x e n : Plane} {i j l : ι} {r : Row}

theorem side (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (hu : ‖u‖ = 1)
    (sg : 0 ≤ det2 a u) (le : |⟪u,a⟫| ≤ ⟪z,a⟫) : 0 ≤ det2 z u := by
  have id : det2 z u = ⟪z,a⟫*det2 a u - ⟪u,a⟫*det2 a z := by
    have id : det2 z u * ⟪a,a⟫ = ⟪z,a⟫*det2 a u - ⟪u,a⟫*det2 a z := by
      simp only [det2,dot_xy];ring
    simpa only [real_inner_self_eq_norm_sq,ha,one_pow,mul_one] using id
  have b : |det2 a z| ≤ det2 a u := by
    apply le_of_sq_le_sq _ sg
    have p := pow_le_pow_left₀ (abs_nonneg _) le 2
    rw [sq_abs] at p
    rw [sq_abs];linarith only [p,unit_lagrange hz ha,unit_lagrange hu ha]
  rw [id,sub_nonneg]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul le b (abs_nonneg _) ((abs_nonneg _).trans le)

theorem inside (t : Tail P C R o ρ B F u v w j x i a h e)
    (hz : ‖z‖ = 1) (le : h ≤ ⟪z,a⟫) : InFan u v (-z) := by
  have s := t.hard.supported
  have D := s.minimum.directions s.radial
  have ref := t.localRef
  have ha := ref.member.2.1
  have sg := opposed_fan s.surrounds.1 ref.member.2.2.2
  apply (fan_iff s.surrounds.1).mpr
  rw [dnegR,← det_flip z u,dnegL,← dnegR]
  exact ⟨side ha hz (D.units _ s.first) sg.1 (by rw [real_inner_comm];exact ref.first.trans le),
    side ha hz (by rw [norm_neg];exact D.units _ s.second)
      (by rw [dnegR,← det_flip v a];exact sg.2)
      (by rw [inner_neg_left,abs_neg,real_inner_comm];exact ref.second.trans le)⟩

def Oriented (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) (a : Plane) (σ H : ℝ) : Prop :=
  ∃ b ∈ activeSet P C R o ρ F, ∃ c ∈ activeSet P C R o ρ F,
    ⟪b,a⟫ ≤ 0 ∧ -0.13 ≤ ⟪c,a⟫ ∧
    σ*det2 a b ≤ -Real.sqrt (1-H^2) ∧ Real.sqrt (1-H^2) ≤ σ*det2 a c ∧
    (⟪c,a⟫ ≤ 0 → 0.991 ≤ σ*det2 a c)

theorem orient (t : Tail P C R o ρ B F u v w j x i a h e) (hh : h ≤ H) :
    ∃ σ : ℝ, |σ| = 1 ∧ Oriented P C R o ρ F a σ H := by
  have s := t.hard.supported
  have D := s.minimum.directions s.radial
  have ref := t.localRef
  have ha := ref.member.2.1
  have sg := opposed_fan s.surrounds.1 ref.member.2.2.2
  have hu := D.units _ s.first
  have hv := D.units _ s.second
  have f := fan_positive hu hv (D.nonopp _ s.first _ s.second) ref.member.2.2.2
    (neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [ha];norm_num)))
  rw [inner_neg_right,inner_add_left] at f
  have lo := real_inner_le_norm (u+v) (-a)
  rw [inner_neg_right,inner_add_left,norm_neg,ha,mul_one] at lo
  have hk := t.long
  unfold gapK at hk
  have p := Long.high_det hu ha (ref.first.trans hh) sg.1
  have m := Long.high_det ha hv (H := H) (by rw [real_inner_comm];exact ref.second.trans hh) sg.2
  have aux {b : Plane} {y : ℝ} (hb : ‖b‖ = 1) (hy : 0 ≤ y)
      (eq : y^2 = (det2 a b)^2) (hl : -0.13 ≤ ⟪b,a⟫) (hh : ⟪b,a⟫ ≤ 0) : 0.991 ≤ y := by
    apply le_of_sq_le_sq _ hy
    nlinarith only [unit_lagrange hb ha,eq,hl,hh]
  rcases le_total ⟪u,a⟫ ⟪v,a⟫ with g|g
  · refine ⟨-1,by norm_num,u,s.first,v,s.second,by linarith only [f,g],
      by linarith only [hk,lo,g],by simpa using p,?_,?_⟩
    · rw [neg_one_mul,← det_flip v a];exact m
    rw [neg_one_mul,← det_flip v a]
    exact aux hv sg.2 (by rw [det_flip v a,neg_sq]) (by linarith only [hk,lo,g])
  refine ⟨1,abs_one,v,s.second,u,s.first,by linarith only [f,g],
    by linarith only [hk,lo,g],?_,by simpa using p,?_⟩
  · rw [one_mul,det_flip a v];exact neg_le_neg m
  rw [one_mul]
  exact aux hu sg.1 rfl (by linarith only [hk,lo,g])

#print axioms inside
#print axioms orient
end Piercing.Low

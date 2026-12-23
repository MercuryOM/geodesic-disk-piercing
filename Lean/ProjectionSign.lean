import Triangle
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Cap

/-- The two choices of sign in section 5, with the original scale restored.
The absolute transverse coordinate is invariant under the reference reflection. -/
def slope (m a : Plane) (k : ℝ) := Real.sqrt (1-k^2)*|det2 m a|

def Printed {ι : Type} (P : Set Plane) (C : ι → Plane) (R : ι → ℝ)
    (o : Plane) (ρ : ℝ) (F : Plane → Plane) (u v : Plane) :=
  ∀ (i : ι) (a : Plane), ‖a‖ = 1 → F (C i) = d P o (C i) • a →
    ρ + d P o (C i)*(slope (midRay u v) a (gapK u v) -
      gapK u v*⟪a,midRay u v⟫) ≤ R i

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w m a : Plane} {i : ι}

theorem corrected (s : Supported P C R o ρ B F u v w)
    (hk : gapK u v < 1/3) (hi : F (C i) = d P o (C i) • a) :
    ρ + d P o (C i)*(slope (midRay u v) a (gapK u v) +
      gapK u v*⟪a,midRay u v⟫) ≤ R i := by
  have H := s.minimum.directions s.radial
  obtain ⟨_,eu,ev⟩ := axes (H.units _ s.first) (H.units _ s.second) s.surrounds.1 hk
  have l := s.projected s.first hi
  have r := s.projected s.second hi
  rw [eu,vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,Grid.dot_turn] at l
  rw [ev,vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,Grid.dot_turn] at r
  unfold slope
  rcases le_total 0 (det2 (midRay u v) a) with p|p
  · rw [abs_of_nonneg p];linarith only [r]
  rw [abs_of_nonpos p];linarith only [l]

theorem coefficient (s : Supported P C R o ρ B F u v w) :
    slope (midRay u v) u (gapK u v) - gapK u v*⟪u,midRay u v⟫ = 1 := by
  have H := s.minimum.directions s.radial
  have hu := H.units _ s.first
  have hv := H.units _ s.second
  have hn := H.nonopp _ s.first _ s.second
  have dot := (mid_dot hu hv hn).1
  have h := unit_lagrange hu (mid_unit hn)
  have h1 : 1-(gapK u v)^2 = det2 (midRay u v) u ^ 2 := by rw [← dot,neg_sq];linarith
  unfold slope
  rw [h1,Real.sqrt_sq_eq_abs,← sq,sq_abs,← dot]
  linarith only [h]

theorem incompatible (s : Supported P C R o ρ B F u v w) :
    ¬ Printed P C R o ρ F u v := by
  intro bad
  obtain ⟨j,hj⟩ := s.first
  have h := bad j u hj.2.1 hj.2.2
  rw [coefficient s,mul_one] at h
  linarith only [h,hj.1,s.minimum.positive]

#print axioms corrected
#print axioms incompatible
end Piercing.Cap

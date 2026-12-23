import Crossing
open Set
open scoped RealInnerProductSpace
namespace Piercing

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ : ℝ} {F : Plane → Plane} {i j : ι}

theorem Minimum.direction (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hi : 0 < d P o (c i) - R i) :
    ∃ u : Plane, ‖u‖ = 1 ∧ F (c i) = d P o (c i) • u := by
  have ne : c i ≠ o := by
    intro he
    rw [he,d_self m.origin] at hi
    linarith [m.radii i,m.positive]
  obtain ⟨v,hv⟩ := step_exists m.region m.origin (m.centers i) ne
  exact ⟨unitDir o v,norm_unit hv.ne,hF.along _ (m.centers i) _ hv⟩

theorem Minimum.sweep (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hi : 0 < d P o (c i) - R i) (hj : 0 < d P o (c j) - R j) :
    ∃ u v f, Sweep P o (c i) (c j) u v (R i) (R j) F f := by
  obtain ⟨u,hu,eu⟩ := m.direction hF hi
  obtain ⟨v,hv,ev⟩ := m.direction hF hj
  obtain ⟨f,hf⟩ := exists_geodesic m.region (m.centers i) (m.centers j)
  exact ⟨u,v,f,m.region,m.origin,m.centers i,m.centers j,hF,hf,hu,hv,eu,ev,
    m.pairs i j,add_pos hi hj⟩

theorem Sweep.not_antipodal {x y u v : Plane} {r s : ℝ} {f : ℝ → Plane}
    (h : Sweep P o x y u v r s F f) : u + v ≠ 0 := by
  intro he
  have hpos := h.positive.trans_le (h.project start_mem).1
  rw [he,inner_zero_left] at hpos
  exact lt_irrefl _ hpos

/-- A support disk gives the first projection inequality of section 3,
    with the original unscaled minimum radius. -/
theorem Minimum.support_bound (m : Minimum P c R o ρ) (hF : Radial P o F)
    {w : Plane} (hw : ‖w‖ = 1) (e : F (c j) = d P o (c j) • w)
    (hj : d P o (c j) - R j = ρ) (i : ι) : ρ - ⟪w,F (c i)⟫ ≤ R i := by
  have h := hF.project m.region m.origin (m.centers j) (m.centers i) hw e
  linarith only [m.pairs j i,h,hj]

theorem Minimum.active (m : Minimum P c R o ρ) (hF : Radial P o F) :
    ∃ j w, d P o (c j) - R j = ρ ∧ ‖w‖ = 1 ∧ F (c j) = d P o (c j) • w ∧
      ∀ i, ρ - ⟪w,F (c i)⟫ ≤ R i := by
  obtain ⟨j,hj⟩ := m.tight
  rw [d_symm] at hj
  obtain ⟨w,hw,e⟩ := m.direction hF (m.positive.trans_eq hj.symm)
  exact ⟨j,w,hj,hw,e,m.support_bound hF hw e hj⟩

theorem Minimum.radial_setup (m : Minimum P c R o ρ) (hu : UniqueAt P o) :
    ∃ F, Radial P o F ∧
      (∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ d P x y) ∧
      (∃ j w, d P o (c j) - R j = ρ ∧ ‖w‖ = 1 ∧ F (c j) = d P o (c j) • w ∧
        ∀ i, ρ - ⟪w,F (c i)⟫ ≤ R i) ∧
      ∀ i j, 0 < d P o (c i) - R i → 0 < d P o (c j) - R j →
        ∃ u v f, Sweep P o (c i) (c j) u v (R i) (R j) F f ∧ u + v ≠ 0 := by
  obtain ⟨F,hF⟩ := radial_exists m.region m.origin hu
  refine ⟨F,hF,fun _ hx _ hy => hF.nonexpansive m.region m.origin hx hy,m.active hF,?_⟩
  intro i j hi hj
  obtain ⟨u,v,f,h⟩ := m.sweep hF hi hj
  exact ⟨u,v,f,h,h.not_antipodal⟩

#print axioms Minimum.radial_setup
#print axioms Minimum.support_bound
#print axioms exact_iff_core
end Piercing

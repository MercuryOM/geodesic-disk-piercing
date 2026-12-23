import Triangle
open Set Real
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Cap
open Inside

/-- The intersection of the rear half-plane and all the front half-planes
whose outward unit normals make an angle at most ω with m. Angles in degrees. -/
def K (m : Plane) (ρ k ω r : ℝ) : Set Plane :=
  {x | -ρ/k ≤ ⟪m,x⟫ ∧ ∀ n : Plane, ‖n‖ = 1 → co ω ≤ ⟪m,n⟫ → ⟪n,x⟫ ≤ r*ρ}

theorem sin15 : cutoff = si 15 := by
  have eq := Real.cos_two_mul (rad 15)
  rw [show 2*rad 15 = π/6 by unfold rad;ring,Real.cos_pi_div_six] at eq
  apply (sq_eq_sq₀ (show 0 ≤ cutoff by linarith [cutoff_bounds.1])
    (si_nn (by norm_num) (by norm_num))).mp
  rw [cut_sq]
  unfold si
  linarith only [eq,Real.sin_sq_add_cos_sq (rad 15)]

theorem co32 : co 32 ≤ Real.sqrt (1-0.522^2) := by
  have h : 0.558 ≤ rad 32 := by unfold rad;linarith [pi_gt_d4]
  have h' : rad 32 ≤ π := (rad_le (by norm_num : (32:ℝ) ≤ 180)).trans_eq rad_pi
  apply le_trans (cos_le_cos_of_nonneg_of_le_pi (by norm_num) h' h)
  apply le_trans (Real.cos_le_one_sub_sq_div_two_add_pow_four _)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B k c t r ω : ℝ} {F : Plane → Plane} {u v w m : Plane}

theorem Shape.subset (h : Shape k c t r) (hm : ‖m‖ = 1)
    (hω : co ω ≤ t) : K m ρ k ω r ⊆ Tri m ρ k c t r := by
  rintro x ⟨a,b⟩
  have front (z : ℝ) (hz : z^2 = c^2) : ⟪vec m t z,x⟫ ≤ r*ρ := by
    apply b _ (Cap.unit hm (by rw [hz,add_comm];exact h.norm))
    rw [vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,Grid.dot_turn,
      det_same,real_inner_self_eq_norm_sq,hm]
    linarith
  refine ⟨?_,front _ (neg_sq _),front _ rfl⟩
  rw [div_le_iff₀ (show 0 < k by linarith [h.lo])] at a
  rw [real_inner_smul_left]
  linarith

theorem exact_cap (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (h : Shape (gapK u v) c t r)
    (angle : co ω ≤ t) :
    ∀ x ∈ K (midRay u v) ρ (gapK u v) ω r, o+x ∈ P := by
  have hm := mid_unit ((s.minimum.directions s.radial).nonopp _ s.first _ s.second)
  exact fun x hx => safe_of_shape s fail h x (h.subset hm angle hx)

theorem narrow_region (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (lo : 1/4 ≤ gapK u v) (hi : gapK u v < 1/3) :
    ∀ x ∈ K (midRay u v) ρ (gapK u v) 32 3.4, o+x ∈ P :=
  exact_cap s fail (short_shape lo hi) co32

theorem wide_region (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (lo : si 15 ≤ gapK u v) (hi : gapK u v < 1/3) :
    ∀ x ∈ K (midRay u v) ρ (gapK u v) 30 (1/si 15), o+x ∈ P := by
  rw [← sin15] at lo ⊢
  apply exact_cap s fail (wide_shape lo hi)
  rw [co,show rad 30 = π/6 by unfold rad;ring,Real.cos_pi_div_six]

#print axioms narrow_region
#print axioms wide_region
end Piercing.Cap

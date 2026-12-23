import KTable
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B k a t : ℝ} {F : Plane → Plane} {u v w e : Plane}

theorem CutRay.direct (cut : CutRay P o e t) (he : ‖e‖ = 1)
    (ha : 0 < a) (ha1 : a ≤ 1) (hk : ⟪v,e⟫ ≤ k)
    (h : t*(a+k) ≤ 2*ρ) (hρ : 0 < ρ) : Guard P o e v ρ a := by
  refine ⟨e,a • e,he,InFan.left _ _,.inl rfl,?_,?_,?_⟩
  · rw [norm_smul,he,Real.norm_eq_abs,abs_of_pos ha,mul_one];exact ha1
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he];simp
  intro l hl hv
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hk a) hl.le).trans ?_
  rcases le_total 0 (a+k) with i|i
  · exact (mul_le_mul_of_nonneg_right (cut l hl hv) i).trans h
  exact (mul_nonpos_of_nonneg_of_nonpos hl.le i).trans (by linarith)

theorem Supported.long_ray (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (he : ‖e‖ = 1) (fan : InFan u v (-e))
    (hu : ⟪u,e⟫ ≤ k) (hv : ⟪v,e⟫ ≤ k) (hk : -1 < k) (hk1 : k ≤ 1)
    (ht : 0 ≤ t) (h : t*(1+3*k) ≤ 4*ρ) : Visible P o (o+t • e) := by
  have m := s.minimum
  by_contra miss
  have cut : CutRay P o e t := by
    intro l hl hv'
    by_contra! hn
    have hI : t/l ∈ timeSet := ⟨div_nonneg ht hl.le,(div_le_one hl).mpr hn.le⟩
    apply miss
    have h1 := (convex_segment o (o+l • e)).segment_subset (left_mem_segment ℝ _ _)
      (line_between o (o+l • e) hI).mem_segment
    have h2 := visible_iff.mpr (h1.trans (visible_iff.mp hv'))
    rwa [linePt,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hl.ne'] at h2
  let a := (1+k)/2
  have ha : 0 < a := by unfold a;linarith
  have ha1 : a ≤ 1 := by unfold a;linarith
  have hb : t*(a+k) ≤ 2*ρ := by unfold a;linarith only [h]
  apply fail
  apply m.of_plan s.radial s.first s.second s.surrounds.1
  exact ⟨e,a,he,fan,ha,ha1,by unfold a;linarith,by unfold a;linarith,
    cut.direct he ha ha1 hu hb m.positive,cut.direct he ha ha1 hv hb m.positive⟩

theorem Supported.bisector (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (hk : 1/7 ≤ gapK u v) (hk1 : gapK u v < 1/3) :
    Visible P o (o+(ρ/gapK u v) • midRay u v) := by
  have H := s.minimum.directions s.radial
  have hn := H.nonopp _ s.first _ s.second
  obtain ⟨a,b⟩ := mid_dot (H.units _ s.first) (H.units _ s.second) hn
  have hf : InFan u v (-(midRay u v)) := by
    unfold midRay
    rw [smul_neg,neg_neg]
    apply InFan.smul _ (inv_nonneg.mpr (norm_nonneg _))
    simpa using (InFan.left u v).mix (InFan.right u v) zero_le_one zero_le_one
  have hk0 : 0 < gapK u v := by linarith
  have hp := s.minimum.positive
  apply s.long_ray fail (mid_unit hn) hf (k := -gapK u v)
    (by linarith) (by linarith) (by linarith) (by linarith) (div_pos hp hk0).le
  rw [div_mul_eq_mul_div,div_le_iff₀ hk0]
  linarith only [mul_le_mul_of_nonneg_left hk hp.le]

#print axioms Supported.long_ray
#print axioms Supported.bisector
end Piercing

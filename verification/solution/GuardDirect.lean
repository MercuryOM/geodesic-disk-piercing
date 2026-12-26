import Double
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a b u v e j : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {r s ρ c t l : ℝ}

theorem guard_direct (he : ‖e‖ = 1) (hρ : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1)
    (h : c ≤ -⟪v,e⟫) : Guard P o e v ρ c := by
  refine ⟨e,c • e,he,InFan.left _ _,Or.inl rfl,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc,he,mul_one]; exact hc1
  · rw [real_inner_smul_left,real_inner_self_eq_norm_sq,he];simp
  intro l hl _
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  exact (mul_nonpos_of_nonneg_of_nonpos hl.le (by linarith)).trans (by linarith)

end Piercing

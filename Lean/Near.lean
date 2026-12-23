import Cut
open Set
namespace Piercing
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B c L : ℝ} {F : Plane → Plane} {u v w e f : Plane}

theorem Supported.near (s : Supported P C R o ρ B F u v w)
    (h : Wing u v e c L) (k : Wing v u f c L)
    (hc3 : 1 ≤ 3*c) (hc1 : c ≤ 1)
    (hl : B*L < 2*ρ) (hk : B*gapK u v < ρ) : GapPoint P C R o F u v := by
  have m := s.minimum
  have H := m.directions s.radial
  have hd := s.surrounds.1
  apply m.of_plan s.radial s.first s.second hd
  obtain ⟨x,hx,ex⟩ := s.clearance.attained
  have hx' : x ∈ frontier Pᶜ := by rwa [frontier_compl]
  have op : IsOpen {y : Plane | dist o y * L < 2*ρ ∧ dist o y * gapK u v < ρ} :=
    (isOpen_lt (show Continuous (fun y => dist o y * L) by fun_prop)
      (continuous_const (y := 2*ρ))).inter
      (isOpen_lt (show Continuous (fun y => dist o y * gapK u v) by fun_prop)
        (continuous_const (y := ρ)))
  obtain ⟨y,⟨hy1,hy2⟩,hy⟩ := mem_closure_iff.mp hx'.1 _ op (by
    change dist o x * L < 2*ρ ∧ dist o x * gapK u v < ρ
    rw [ex]; exact ⟨hl,hk⟩)
  have ne : y ≠ o := fun h' => hy (h'.symm ▸ m.origin)
  refine cut_plan hd (H.units _ s.first) (H.units _ s.second) h k m.positive hc3 hc1
    (norm_unit ne) (cut_exterior hy m.origin) hy1.le ?_
  intro hf
  have hnorm := norm_pos_iff.mpr (H.nonopp _ s.first _ s.second)
  have fill := (m.closed_fan s.radial s.first s.second hd).2
  have mem := fill _ (hf.smul (dist_nonneg (x := o) (y := y))) (by
    rw [norm_smul,norm_unit ne,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,mul_one]
    apply (le_div_iff₀ hnorm).mpr
    unfold gapK at hy2
    linarith only [hy2])
  rw [dir_mul ne,add_sub_cancel] at mem
  exact hy mem

#print axioms Supported.near
end Piercing


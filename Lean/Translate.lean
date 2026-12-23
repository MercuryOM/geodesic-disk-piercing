import Reference
open Set
open scoped RealInnerProductSpace
namespace Piercing.Grid

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B t : ℝ} {F : Plane → Plane} {i j : ι} {u v U V W : Plane} {r : Row}

private theorem scaled_virtual (s : Supported P c R o ρ B F U V W) (h : Reference P c R o ρ F j v)
    (g : Range r (ratio P o (c j) (R j) ρ)) (ht : 0 < t) (he : t*ρ = M)
    (hu : ‖u‖ = 1) (hi : F (c i) = d P o (c i) • u) :
    M^2*((t*d P o (c i))^2+(r.A:ℝ)^2)-2*M*r.A*(t*d P o (c i))*(M*⟪u,v⟫)
        ≤ (M*(t*R i)+M*r.A)^2 ∧
    M*(t*d P o (c i)-t*R i) ≤ (r.A:ℝ)*(M+M*⟪u,v⟫) := by
  have hv := range_virtual s h g ht he
  have e := hv i
  rw [hi,dist_eq_norm,sub_zero] at e
  have bound : ‖(t*d P o (c i)) • u - (r.A:ℝ) • v‖ ≤ t*R i+r.A := by
    have h' := mul_le_mul_of_nonneg_left e ht.le
    rw [mul_add,mul_div_cancel₀ _ ht.ne'] at h'
    rw [← smul_smul,← show t • (((r.A:ℝ)/t) • v) = (r.A:ℝ) • v by
      rw [smul_smul,mul_div_cancel₀ _ ht.ne'],← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact h'
  have hs := pow_le_pow_left₀ (norm_nonneg _) bound 2
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    hu,h.unit,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg M)]
  have q := (hv.radius4 s.minimum hu h.unit hi).2
  rw [sub_zero,div_mul_eq_mul_div] at q
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ ht).mp q) base_pos.le]

private theorem root_scale (g : Good r) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {J : ℝ}
    (h : M*J ≤ M * |det2 v u| *r.T - |M*⟪u,v⟫| * r.U) :
    J ≤ M * max 0 (Real.sqrt (1-⟪u,v⟫^2) * Real.sqrt (1-((r.U:ℝ)/M)^2)
      - |⟪u,v⟫| * ((r.U:ℝ)/M)) := by
  have hx : 0 ≤ (r.U:ℝ)/M := div_nonneg (g.low.trans g.le) base_pos.le
  have hy : (r.U:ℝ)/M < 1 := (div_lt_one base_pos).mpr g.upper
  have hpos : 0 ≤ 1-((r.U:ℝ)/M)^2 := by nlinarith
  have hT : (r.T:ℝ) ≤ M*Real.sqrt (1-((r.U:ℝ)/M)^2) := by
    have hs : (M*Real.sqrt (1-((r.U:ℝ)/M)^2))^2 = M^2-(r.U:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt hpos,mul_sub,mul_one,← mul_pow,mul_div_cancel₀ _ base_pos.ne']
    nlinarith only [hs,g.root,mul_nonneg base_pos.le (Real.sqrt_nonneg (1-((r.U:ℝ)/M)^2))]
  have hD := unit_lagrange hu hv
  rw [← eq_sub_of_add_eq hD,Real.sqrt_sq_eq_abs]
  rw [abs_mul,abs_of_pos base_pos] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) base_pos.le)
  apply le_of_mul_le_mul_left _ base_pos
  linarith only [h,mul_le_mul_of_nonneg_left hT (mul_nonneg base_pos.le (abs_nonneg (det2 v u))),
    congrArg (fun x => M * |⟪u,v⟫| *x) (mul_div_cancel₀ (r.U:ℝ) base_pos.ne')]

theorem translated (s : Supported P c R o ρ B F U V W) (h : Reference P c R o ρ F j v)
    (g : Range r (ratio P o (c j) (R j) ρ)) (ht : 0 < t) (he : t*ρ = M)
    (hu : ‖u‖ = 1) (hi : F (c i) = d P o (c i) • u) :
    Spec r (M*⟪u,v⟫) (M * |det2 v u|) (t*d P o (c i)) (t*R i) := by
  have m := s.minimum
  have hd := d_nonneg P o (c i)
  obtain ⟨a,b⟩ := scaled_virtual s h g ht he hu hi
  refine ⟨mul_nonneg ht.le hd,he.symm.trans_le (mul_le_mul_of_nonneg_left (m.radii i) ht.le),
    mul_nonneg base_pos.le (abs_nonneg _),?_,?_,range_low m h g ht he i,?_,a,b⟩
  · rw [mul_pow,mul_pow,sq_abs]
    linarith only [congrArg (fun x => M^2*x) (unit_lagrange hu h.unit)]
  · have e := m.bound i
    rw [d_symm] at e
    linarith only [he,mul_le_mul_of_nonneg_left e ht.le]
  intro J _ hj
  have hs := s.radius3 hu h.unit hi h.image (ref_pos m h)
    (div_nonneg (g.valid.low.trans g.valid.le) base_pos.le)
    ((div_lt_one base_pos).mpr g.valid.upper) (range_high m h g)
  have hJ := root_scale g.valid hu h.unit hj
  linarith only [mul_le_mul_of_nonneg_left hJ (mul_nonneg ht.le hd),
    mul_le_mul_of_nonneg_left hs (mul_nonneg base_pos.le ht.le),congrArg (fun x => M*x) he]

#print axioms translated
end Piercing.Grid

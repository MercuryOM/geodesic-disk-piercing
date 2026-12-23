import MidGuard
open Set
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {u v : Plane} {c t k y L σ m : ℝ}

theorem build_wing (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hd : det2 u v = σ*(2*k*y)) (hdot : ⟪u,v⟫ = 2*k^2-1)
    (hs : σ=1 ∨ σ= -1) (hk : 0 < k) (hk1 : k < 1/3)
    (hy : 0 < y) (hy' : y^2 = 1-k^2) (hc : 0 < c) (ht : 0 ≤ t)
    (hct : c^2+t^2 = 1) (hfar : c*(1-2*k^2)-t*(2*k*y) ≤ -m)
    (hL : |2*(c*y-t*k)| ≤ L) : ∃ e, Wing u v e c L m := by
  let e := (-c) • u + (-(σ*t)) • Grid.turn u
  have ss : σ^2=1 := by rcases hs with rfl|rfl <;> norm_num
  have he : ‖e‖ = 1 := by
    have he := Grid.norm_pair hu (-c) (-(σ*t))
    change ‖e‖^2 = _ at he
    rw [neg_sq,neg_sq,mul_pow,ss] at he
    nlinarith only [he,hct,norm_nonneg e]
  have da : ⟪u,e⟫ = -c := by
    unfold e
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      Grid.dot_turn,det_same,real_inner_self_eq_norm_sq,hu]
    ring
  have db : ⟪v,e⟫ = c*(1-2*k^2)-t*(2*k*y) := by
    unfold e
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,Grid.dot_turn,
      hd,real_inner_comm u v,hdot]
    linear_combination -2*t*k*y*ss
  have d1 : det2 u e = -(σ*t) := by
    unfold e
    rw [← Grid.dot_turn,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      Grid.dot_turn,det_same,real_inner_self_eq_norm_sq,Grid.norm_turn,hu]
    ring
  have d2 : det2 e v = -σ*(c*(2*k*y)+t*(1-2*k^2)) := by
    unfold e
    rw [det_flip,det_mix,det_flip v u,hd,← Grid.dot_turn]
    have h : ⟪Grid.turn u,Grid.turn v⟫ = ⟪u,v⟫ := by
      rw [dot_xy,dot_xy]
      change (-u 1)*(-v 1)+u 0*v 0 = _
      ring
    rw [h,hdot];ring
  have h0 : 0 < 1-2*k^2 := by nlinarith only [hk,hk1]
  have b := add_pos_of_pos_of_nonneg (mul_pos hc (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hk) hy))
    (mul_nonneg ht h0.le)
  have hk' : 0 < 2*k*y := by positivity
  refine ⟨e,he,?_,da,db.trans_le hfar,?_,?_⟩
  · rcases hs with rfl|rfl
    · apply (fan_iff (show 0 < det2 u v by rw [hd,one_mul];exact hk')).mpr
      rw [dnegR,dnegL,d1,d2];constructor <;> linarith
    apply InFan.swap
    apply (fan_iff (show 0 < det2 v u by rw [det_flip,hd];linarith)).mpr
    rw [dnegR,dnegL,det_flip v e,det_flip e u,d1,d2];constructor <;> linarith
  · rw [d2,hd]
    rcases hs with rfl|rfl <;> linarith only [mul_pos b hk']
  have sq : ‖(2*c) • e + u + v‖^2 = (2*(c*y-t*k))^2 := by
    rw [norm_add_sq_real,norm_add_sq_real,Grid.norm_axis he,hu,hv,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,real_inner_comm u e,real_inner_comm v e,da,db,hdot]
    linear_combination -4*c^2*hy' - 4*k^2*hct
  apply le_trans _ hL
  exact le_of_sq_le_sq (by rw [sq,sq_abs]) (abs_nonneg _)

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B c L m : ℝ} {F : Plane → Plane} {u v w e f : Plane}

theorem near (s : Supported P C R o ρ B F u v w)
    (h : Wing u v e c L m) (k : Wing v u f c L m)
    (hc : 0 < c) (hc3 : m ≤ c) (hc1 : c ≤ 1)
    (hl : B*L < 2*ρ) (hk : B*gapK u v < ρ) : PlanGap P o u v ρ c m := by
  have mn := s.minimum
  have H := mn.directions s.radial
  have hd := s.surrounds.1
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
  have ne : y ≠ o := fun h' => hy (h'.symm ▸ mn.origin)
  refine cut_plan hd (H.units _ s.first) (H.units _ s.second) h k mn.positive hc hc3 hc1
    (norm_unit ne) (cut_exterior hy mn.origin) hy1.le ?_
  intro hf
  have hnorm := norm_pos_iff.mpr (H.nonopp _ s.first _ s.second)
  have fill := (mn.closed_fan s.radial s.first s.second hd).2
  have mem := fill _ (hf.smul (dist_nonneg (x := o) (y := y))) (by
    rw [norm_smul,norm_unit ne,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,mul_one]
    apply (le_div_iff₀ hnorm).mpr
    unfold gapK at hy2
    linarith only [hy2])
  rw [dir_mul ne,add_sub_cancel] at mem
  exact hy mem

end Piercing.Mid

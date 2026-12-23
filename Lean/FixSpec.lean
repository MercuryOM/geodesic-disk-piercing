import FixTri
open Set
open scoped RealInnerProductSpace
namespace Piercing.Fix
open Grid (base_pos hstar)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B q σ b c t : ℝ} {F : Plane → Plane} {u v w m a z x : Plane} {i j : ι} {r : Row}

theorem xy_norm (hm : ‖m‖ = 1) (ha : ‖a‖ = 1) (hs : |σ| = 1) :
    X m a ^ 2 + Y m σ a ^ 2 = M^2 := by
  rw [X,Y,mul_pow,mul_pow,mul_pow σ,← sq_abs σ,hs,one_pow,one_mul,← mul_add,add_comm (⟪a,m⟫^2),
    unit_lagrange ha hm,mul_one]

theorem xy_dot (hm : ‖m‖ = 1) (hs : |σ| = 1) :
    X m a * X m z + Y m σ a * Y m σ z = M*(M*⟪a,z⟫) := by
  rw [X,X,Y,Y,dot_frame a z hm]
  have h : σ^2=1 := by rw [← sq_abs,hs,one_pow]
  linear_combination M^2*det2 m a*det2 m z*h

theorem make_spec (h : Hard P C R o ρ B F u v w j x)
    (hm : ‖midRay u v‖ = 1) (hs : |σ| = 1) (hz : ‖z‖ = 1) (hq : 0 < q) (eq : q*ρ = M)
    (config : Config r (gapK u v) c t b (X (midRay u v) z) (Y (midRay u v) σ z))
    (low : r.L ≤ Grid.ratio P o (C j) (R j) ρ) (virt : Virtual C R F z (r.A/q) 0)
    (ha : ‖a‖ = 1) (hi : F (C i) = d P o (C i) • a) :
    Spec r (gapK u v) c t b (X (midRay u v) z) (Y (midRay u v) σ z)
      (X (midRay u v) a) (Y (midRay u v) σ a) (M*⟪a,z⟫) (q*d P o (C i)) (q*R i) := by
  have s := h.supported
  have g := s.minimum
  have hr := g.radii i
  have hd := d_nonneg P o (C i)
  have hb := g.bound i
  rw [d_symm] at hb
  refine ⟨config,mul_nonneg hq.le hd,eq.symm.trans_le (mul_le_mul_of_nonneg_left hr hq.le),
    xy_norm hm ha hs,xy_dot hm hs,?_,?_,?_,?_,?_,?_⟩
  · have l := real_inner_le_norm a z
    rw [ha,hz,mul_one] at l
    exact mul_le_of_le_one_right base_pos.le l
  · linarith only [eq,mul_le_mul_of_nonneg_left hb hq.le]
  · rcases le_or_gt (d P o (C i)) (R i) with le|le
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le hq.le)
        base_pos.le)
    apply min_le_of_right_le
    have hl := (le_div_iff₀ ((g.positive.trans_le hr).trans le)).mp (low.trans (h.ref.min i le))
    change (r.L:ℝ)*d P o (C i) ≤ M*(R i-ρ) at hl
    linarith only [mul_le_mul_of_nonneg_left hl hq.le,congrArg (fun y => M*y) eq]
  · have hp := Cap.corrected s h.small hi
    unfold Cap.slope at hp
    rw [abs_y _ _ hs,X]
    linarith only [mul_le_mul_of_nonneg_left hp (mul_pos base_pos hq).le,
      congrArg (fun y => M*y) eq]
  · have e := virt i
    rw [hi,dist_eq_norm,sub_zero] at e
    have H : ‖(q*d P o (C i)) • a - (r.A:ℝ) • z‖ ≤ q*R i + r.A := by
      have l := mul_le_mul_of_nonneg_left e hq.le
      rw [mul_add,mul_div_cancel₀ _ hq.ne'] at l
      rw [← smul_smul,← show q • (((r.A:ℝ)/q) • z) = (r.A:ℝ) • z by
        rw [smul_smul,mul_div_cancel₀ _ hq.ne'],← smul_sub,norm_smul,Real.norm_of_nonneg hq.le]
      exact l
    have l := pow_le_pow_left₀ (norm_nonneg _) H 2
    rw [norm_sub_sq_real,Grid.norm_axis ha,Grid.norm_axis hz,real_inner_smul_left,
      real_inner_smul_right] at l
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg M)]
  have l := (virt.radius4 g ha hz hi).2
  rw [sub_zero,div_mul_eq_mul_div] at l
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mp l) base_pos.le]

#print axioms make_spec
end Piercing.Fix

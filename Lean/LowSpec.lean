import LowSlope
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Low
open Grid (base base_pos)
open Long (Gate edge)
open Fix (X Y)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H σ q : ℝ} {F : Plane → Plane} {u v w a z x e n : Plane} {i j l : ι} {r : Row}

set_option maxHeartbeats 1600000 in
theorem make_spec (t : Tail P C R o ρ B F u v w j x i a h e)
    (hs : |σ| = 1) (hq : 0 < q) (eq : q*ρ = M)
    (cfg : Config r H) (lo : (r.L:ℝ) ≤ M*h) (hh : h ≤ H)
    (ori : r.strong = true → Oriented P C R o ρ F a σ H)
    (hz : ‖z‖ = 1) (img : F (C l) = d P o (C l) • z) :
    Spec r (X a z) (Y a σ z) (q*d P o (C l)) (q*R l) := by
  have s := t.hard.supported
  have g := s.minimum
  have ref := t.localRef
  obtain ⟨hp,ha,hi,_⟩ := ref.member
  have pd : 0 < d P o (C i) := by linarith only [hp,g.positive,g.radii i]
  have rd : R i - ρ ≤ H*d P o (C i) := (div_le_iff₀ pd).mp (ref.ratio.trans_le hh)
  have hd := d_nonneg P o (C l)
  have hb := g.bound l
  rw [d_symm] at hb
  have virt : Virtual C R F a (r.A/q) 0 := by
    apply g.virtual_scaled s.radial ha hi rfl hp.le
    have b : M*d P o (C i) ≤ (r.A:ℝ)*(ρ + (d P o (C i)-R i)) := by
      apply le_of_mul_le_mul_left _ base_pos
      have y := cfg.virt
      rw [cfg.eq] at y
      linarith only [mul_le_mul_of_nonneg_right y pd.le,
        mul_le_mul_of_nonneg_left rd (mul_pos cfg.ap base_pos).le]
    rw [div_le_div_iff₀ (add_pos g.positive hp) hq]
    linarith only [b,congrArg (fun y => y*d P o (C i)) eq]
  refine ⟨cfg.ap,cfg.l0,cfg.l1,cfg.tl,by rw [cfg.eq];exact mul_nonneg base_pos.le cfg.hl,
    mul_nonneg hq.le hd,eq.symm.trans_le (mul_le_mul_of_nonneg_left (g.radii l) hq.le),
    Fix.xy_norm ha hz hs,?_,?_,?_,fun a' => (slopes s ha hs hq eq cfg (ori a') img).1,
    fun a' => (slopes s ha hs hq eq cfg (ori a') img).2,?_,?_⟩
  · linarith only [eq,mul_le_mul_of_nonneg_left hb hq.le]
  · intro high
    rcases le_or_gt (d P o (C l)) (R l) with le|le
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le hq.le)
        base_pos.le)
    apply min_le_of_right_le
    rw [cfg.eq,X] at high
    have hf := inside t hz (hh.trans (le_of_mul_le_mul_left high base_pos))
    have low := ref.min l z ⟨sub_pos.mpr le,hz,img,hf⟩
    have rl := (le_div_iff₀ ((g.positive.trans_le (g.radii l)).trans le)).mp low
    linarith only [mul_le_mul_of_nonneg_left rl (mul_pos base_pos hq).le,
      mul_le_mul_of_nonneg_right lo (mul_nonneg hq.le hd),congrArg (fun y => M*y) eq]
  · have rad := s.radius3 hz ha img hi pd cfg.hl (by linarith only [cfg.hh]) rd
    have k : Real.sqrt (1-⟪z,a⟫^2) = |det2 a z| := by
      rw [show 1-⟪z,a⟫^2 = (det2 a z)^2 by linarith only [unit_lagrange hz ha],
        Real.sqrt_sq_eq_abs]
    rw [k] at rad
    have le := le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hd) _) rad
    rw [Fix.abs_y _ _ hs,X,abs_mul,abs_of_pos base_pos,cfg.eq]
    have y := mul_le_mul_of_nonneg_right cfg.th (mul_nonneg
      (mul_nonneg base_pos.le (abs_nonneg (det2 a z))) (mul_nonneg hq.le hd))
    linarith only [y,mul_le_mul_of_nonneg_left le (mul_nonneg (sq_nonneg M) hq.le),
      congrArg (fun y => M^2*y) eq]
  · have v := virt l
    rw [img,dist_eq_norm,sub_zero] at v
    have b : ‖(q*d P o (C l)) • z - (r.A:ℝ) • a‖ ≤ q*R l + r.A := by
      have k := mul_le_mul_of_nonneg_left v hq.le
      rw [mul_add,mul_div_cancel₀ _ hq.ne'] at k
      rw [← smul_smul,← show q • (((r.A:ℝ)/q) • a) = (r.A:ℝ) • a by
        rw [smul_smul,mul_div_cancel₀ _ hq.ne'],← smul_sub,norm_smul,Real.norm_of_nonneg hq.le]
      exact k
    have k := pow_le_pow_left₀ (norm_nonneg _) b 2
    rw [norm_sub_sq_real,Grid.norm_axis hz,Grid.norm_axis ha,real_inner_smul_left,
      real_inner_smul_right] at k
    rw [X]
    linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg M)]
  have k := (virt.radius4 g hz ha img).2
  rw [sub_zero,div_mul_eq_mul_div] at k
  rw [X]
  linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hq).mp k) base_pos.le]

#print axioms make_spec
end Piercing.Low

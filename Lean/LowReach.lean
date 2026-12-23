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

variable {D N T : ℝ}

theorem Dual.dot (g : Dual r D N (M*⟪z,a⟫) T) (hn : 0 ≤ N)
    (ha : ‖a‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (le : T ≤ M*⟪a,w⟫) :
    D*⟪w,z⟫ ≤ r.rad := by
  have p : M*‖D • z + N • a‖ ≤ (r.rad:ℝ)*M+N*T := by
    apply le_of_sq_le_sq _ g.1
    rw [mul_pow,norm_add_sq_real,Grid.norm_axis hz,Grid.norm_axis ha,real_inner_smul_left,
      real_inner_smul_right]
    linarith only [g.2]
  have e := real_inner_le_norm w (D • z + N • a)
  rw [hw,one_mul,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm a w] at e
  apply le_of_mul_le_mul_left _ base_pos
  linarith only [p,mul_le_mul_of_nonneg_left le hn,mul_le_mul_of_nonneg_left e base_pos.le]

def room (a n : Plane) (H B ρ : ℝ) := Gate a n H B (max (15/4*ρ) B)

theorem ball {p : Plane} (hp : ‖p‖ ≤ B) : p ∈ room a n H B ρ := by
  refine ⟨hp.trans (le_max_right _ _),?_⟩
  intro w hw _ _
  exact (real_inner_le_norm _ _).trans (by rw [hw,one_mul];exact hp)

theorem point (cfg : Config r H) (ha : ‖a‖ = 1) (hz : ‖z‖ = 1)
    (hn : ‖n‖ = 1) (hn' : r.strong = false → n = σ • Grid.turn a)
    (hq : 0 < q) (eq : q*ρ = M) (rad : (r.rad:ℝ) ≤ q*B)
    (reach : Reach r (X a z) (Y a σ z) D) : (D/q) • z ∈ room a n H B ρ := by
  obtain ⟨d,cap,N,nn,g⟩ := reach
  have hd := base_pos.trans_le d
  refine ⟨?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (div_pos hd hq).le,hz,mul_one,div_le_iff₀ hq]
    rcases le_max_iff.mp cap with h|h
    · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hq.le)
      linarith only [h,eq]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)
    linarith only [h,rad]
  intro w hw wa wn
  rw [real_inner_smul_right,div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm B]
  apply le_trans _ rad
  rcases g with g|⟨h,g⟩
  · exact g.dot nn ha hz hw (by rw [cfg.eq];linarith only [mul_le_mul_of_nonneg_left wa base_pos.le])
  have y : Y a σ z = M*⟪z,n⟫ := by rw [hn' h,real_inner_smul_right,Grid.dot_turn,Y]
  rw [y] at g
  exact g.dot nn hn hz hw (cfg.wall.trans (mul_le_mul_of_nonneg_left wn base_pos.le))

theorem along (p : D • z ∈ room a n H B ρ) (hp : 0 < B)
    (hl : 0 ≤ T) (ht : T < D) : T • z ∈ interior (room a n H B ρ) := by
  have h0 : (0:Plane) ∈ interior (room a n H B ρ) := by
    refine interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self hp : (0:Plane) ∈ Metric.ball 0 B)

    intro x hx
    exact ball (by simpa using (Metric.mem_ball.mp hx).le)
  rcases hl.eq_or_lt with h|h
  · rwa [← h,zero_smul]
  have hd := h.trans ht
  apply (Long.gate_convex _ _ _ _ _).openSegment_interior_self_subset_interior h0 p
  refine ⟨1-T/D,T/D,sub_pos.mpr ((div_lt_one hd).mpr ht),div_pos h hd,sub_add_cancel _ _,?_⟩
  rw [smul_zero,zero_add,smul_smul,div_mul_cancel₀ _ hd.ne']

def Safe (P : Set Plane) (o a n : Plane) (H B ρ : ℝ) : Prop :=
  ∀ p ∈ room a n H B ρ, o+p ∈ P

theorem Safe.see (s : Safe P o a n H B ρ) {p y : Plane}
    (hp : p ∈ room a n H B ρ) (hy : y ∈ room a n H B ρ) : Visible P (o+p) (o+y) := by
  intro t ht
  rw [show linePt (o+p) (o+y) t = o+((1-t) • p + t • y) by unfold linePt;module]
  exact s _ (Long.gate_convex _ _ _ _ _ hp hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))

theorem Safe.inner (s : Safe P o a n H B ρ) {p : Plane}
    (hp : p ∈ interior (room a n H B ρ)) : o+p ∈ interior P := by
  refine interior_maximal ?_
    (isOpen_interior.preimage (by fun_prop : Continuous (fun x : Plane => x-o)))
    (show o+p ∈ {x : Plane | x-o ∈ interior (room a n H B ρ)} by simpa using hp)
  intro y hy
  have e := s (y-o) (interior_subset hy)
  rwa [add_sub_cancel] at e

#print axioms point
#print axioms along
end Piercing.Low


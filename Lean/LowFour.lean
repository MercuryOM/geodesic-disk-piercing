import LowHit
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Low
open Grid (base base_pos)
open Long (Gate edge)
open Fix (X Y)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H σ q : ℝ} {F : Plane → Plane} {u v w a z x e n : Plane} {i j l : ι} {r : Row}

def Valid (r : Row) : Prop :=
  0 ≤ r.H ∧ 2*r.H ≤ base ∧ 0 ≤ r.T ∧ r.T^2+r.H^2 ≤ base^2 ∧
  2*r.W*base ≤ r.T*base-1732050807569*r.H ∧
  0 < r.A ∧ base^2 ≤ r.A*(base-r.H) ∧ 0 ≤ r.L ∧ r.L ≤ base ∧
  2*base^2 ≤ (base-r.H)*r.rad

instance (r : Row) : Decidable (Valid r) := by unfold Valid;infer_instance

theorem config (g : Valid r) (he : (r.H:ℝ) = M*H) : Config r H := by
  have e : 0 ≤ (r.H:ℝ) ∧ 2*(r.H:ℝ) ≤ M ∧ 0 ≤ (r.T:ℝ) ∧ (r.T:ℝ)^2+(r.H:ℝ)^2 ≤ M^2 ∧
      2*(r.W:ℝ)*M ≤ (r.T:ℝ)*M-1732050807569*(r.H:ℝ) ∧
      0 < (r.A:ℝ) ∧ M^2 ≤ (r.A:ℝ)*(M-r.H) ∧ 0 ≤ (r.L:ℝ) ∧ (r.L:ℝ) ≤ M ∧
      2*M^2 ≤ (M-r.H)*(r.rad:ℝ) := by
    unfold Valid at g;unfold M;exact_mod_cast g
  obtain ⟨hl,hh,tl,th,w,a,b,c,d,f⟩ := e
  have h0 : 0 ≤ H := nonneg_of_mul_nonneg_right (he ▸ hl : 0 ≤ M*H) base_pos
  have hi : H ≤ 1/2 := by apply le_of_mul_le_mul_left _ base_pos;linarith only [he,hh]
  have t : (r.T:ℝ) ≤ M*Real.sqrt (1-H^2) := by
    apply le_of_sq_le_sq _ (mul_nonneg base_pos.le (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt (by nlinarith only [h0,hi])]
    rw [he] at th
    linarith only [th]
  refine ⟨h0,hi,he,tl,t,?_,a,b,c,d,?_⟩
  · unfold Long.edge
    have q : M*Real.sqrt 3 ≤ 1732050807569 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
      norm_num [M,base]
    apply le_of_mul_le_mul_left _ base_pos
    rw [he] at w
    linarith only [w,mul_le_mul_of_nonneg_left t base_pos.le,
      mul_le_mul_of_nonneg_right q (mul_nonneg base_pos.le h0)]
  rw [he] at f
  apply le_of_mul_le_mul_left _ base_pos
  linarith only [f]

def Band (b L U : ℤ) : Prop :=
  ∀ {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h : ℝ} {F : Plane → Plane} {u v w x a e : Plane} {i j : ι},
    Tail P C R o ρ B F u v w j x i a h e →
    (b:ℝ)*ρ ≤ M*B → (L:ℝ) ≤ M*h → M*h ≤ U →
    Pierces (fun l => geoDisk P (C l) (R l)) P 4

theorem four (val : Valid r) (vf : Verified r) : Band r.rad r.L r.H := by
  intro ι P C R o ρ B h F u v w x a e i j t rad lo hi
  let H := (r.H:ℝ)/M
  have cfg := config (H := H) val (by rw [mul_div_cancel₀ _ base_pos.ne'])
  have hh : h ≤ H := (le_div_iff₀ base_pos).mpr (by rwa [mul_comm])
  have s := t.hard.supported
  have m := s.minimum
  have ha := t.localRef.member.2.1
  have hp := m.positive.trans s.clearance.strict
  have dist : 2*ρ ≤ (1-H)*B := by
    apply le_of_mul_le_mul_left _ base_pos
    linarith only [mul_le_mul_of_nonneg_right cfg.rad m.positive.le,
      mul_le_mul_of_nonneg_left rad (show 0 ≤ 1-H by linarith only [cfg.hh])]
  obtain ⟨n,hn,gate⟩ := t.gate H hh cfg.hh dist
  have unit : ‖n‖ = 1 := by rcases hn with rfl|rfl <;> simp [Grid.norm_turn,ha]
  have safe : Safe P o a n H B ρ := by
    intro p h
    rcases le_max_iff.mp h.1 with y|y
    · exact gate p ⟨y,h.2⟩
    exact s.clearance.inner (by rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left];exact y)
  have choice : ∃ σ : ℝ, |σ| = 1 ∧ (r.strong = false → n = σ • Grid.turn a) ∧
      (r.strong = true → Oriented P C R o ρ F a σ H) := by
    cases r.strong
    · rcases hn with h|h
      · exact ⟨-1,by norm_num,by simp [h],by simp⟩
      exact ⟨1,abs_one,by simp [h],by simp⟩
    obtain ⟨σ,p,q⟩ := orient t hh
    exact ⟨σ,p,by simp,fun _ => q⟩
  obtain ⟨σ,hs,align,ori⟩ := choice
  let q := M/ρ
  have hq := show 0 < q from div_pos base_pos m.positive
  have eq := show q*ρ = M from div_mul_cancel₀ _ m.positive.ne'
  have rt : (r.rad:ℝ) ≤ q*B := by
    unfold q;rw [div_mul_eq_mul_div,le_div_iff₀ m.positive];exact rad
  refine ⟨fun j => Grid.place o q (site r a σ j),?_,?_⟩
  · intro j
    exact safe _ (site_in ha hs hq rt vf j cfg)
  intro l
  obtain ⟨z,hz,img⟩ := Grid.vector_direction s l
  exact disk m s.radial safe ha hs hq eq cfg rt hp unit align vf hz img
    (make_spec t hs hq eq cfg lo hh ori hz img)

#print axioms config
#print axioms four
end Piercing.Low

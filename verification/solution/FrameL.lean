import RegionL
import LocalRate
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w e : Plane} {ρ B h : ℝ} {F : Plane → Plane} {R : Layout} {i : ι}

theorem frame_L (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) (hk : gapK u v < 0.13)
    (row : LRow R) (lh : gapK u v ≤ R.R.H) (size : ρ*R.B ≤ B)
    (he : ‖e‖ = 1) (fan : InFan u v (-e))
    (eu : |⟪u,e⟫| ≤ R.R.H) (ev : |⟪v,e⟫| ≤ R.R.H) :
    ∃ C : Chart, C.ρ=ρ ∧ C.e=e ∧ C.region o R ⊆ P ∧
      ∃ a ∈ activeSet P c r o ρ F, ∃ b ∈ activeSet P c r o ρ F,
        |C.Xc a| ≤ R.R.H ∧ |C.Xc b| ≤ R.R.H ∧ C.Yc a ≤ -R.R.T ∧
        R.R.T ≤ C.Yc b ∧ (R.R.strong = true → C.Xc a ≤ 0 ∧ -0.13 ≤ C.Xc b) := by
  have g := s.minimum
  have D := g.directions s.radial
  have hu := D.units _ s.first
  have hv := D.units _ s.second
  have hn := D.nonopp _ s.first _ s.second
  have hp := g.positive
  have high : R.R.H ≤ 1/2 := by linarith only [row.range.2.2]
  have low := row.range.1.trans row.range.2.1
  have big : 2*ρ ≤ (1-gapK u v)*B := by
    linarith only [mul_le_mul_of_nonneg_right lh (hp.trans s.clearance.strict).le,
      mul_le_mul_of_nonneg_left size (sub_nonneg.mpr (show R.R.H ≤ 1 by linarith)),
      mul_lt_mul_of_pos_left row.span.2 hp]
  have W := Piercing.Long.wall_case s fail hk big
  have fill : Filled P o u v (15/4*ρ) := by
    intro p hf hl
    apply (g.closed_fan s.radial s.first s.second s.surrounds.1).2 _ hf
    apply hl.trans
    rw [le_div_iff₀ (norm_pos_iff.mpr hn)]
    unfold gapK at hk
    linarith only [mul_lt_mul_of_pos_right hk hp,hp]
  obtain ⟨n,orient,gate⟩ := W.gate s.clearance fill hu hv he fan low high
    (by rw [real_inner_comm u e];exact eu) (by rw [real_inner_comm v e];exact ev)
  have sub (C : Chart) (sc : C.ρ=ρ) (ax : C.e=e)
      (ok : R.R.strong = true ∨ C.vertical = n) : C.region o R ⊆ P := by
    intro x hx
    have t := hx.1
    rw [sc,mul_max_of_nonneg _ _ hp.le] at t
    rcases le_max_iff.mp t with h|h
    · apply s.clearance.inner
      rw [mem_closedBall,dist_eq_norm]
      exact h.trans size
    have a : x-o ∈ Piercing.Long.Gate e n R.R.H B (15/4*ρ) := by
      refine ⟨by linarith,?_⟩
      intro z hz l r
      apply le_trans _ size
      rw [← sc]
      apply hx.2 z hz
      · rw [Chart.Xc,ax,real_inner_comm e z];exact l
      rcases ok with k|k
      · exact Or.inl k
      right
      rwa [← k,C.vertical_dot] at r
    simpa using gate _ a
  have sum : ⟪u,e⟫+⟪v,e⟫ < 0 := by
    have a := fan_positive hu hv hn fan (neg_ne_zero.mpr
      (norm_ne_zero_iff.mp (by rw [he];norm_num)))
    rw [inner_neg_right,inner_add_left] at a
    linarith
  have bound : -2*gapK u v ≤ ⟪u,e⟫+⟪v,e⟫ := by
    have q := real_inner_le_norm (u+v) (-e)
    rw [norm_neg,he,inner_neg_right,inner_add_left] at q
    unfold gapK
    linarith
  have ot := opposed_fan s.surrounds.1 fan
  have td : R.R.T ≤ Real.sqrt (1-R.R.H^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by nlinarith)]
    exact row.safe.2.1
  have h1 := td.trans (Piercing.Long.high_det hu he (by rw [real_inner_comm u e];exact eu) ot.1)
  have h2 := td.trans (Piercing.Long.high_det he hv ev ot.2)
  have choose : (⟪u,e⟫ ≤ ⟪v,e⟫ ∧ R.R.strong = true ∨ R.R.strong = false ∧ n = -Piercing.Basis.turn e) ∨
      (⟪v,e⟫ ≤ ⟪u,e⟫ ∧ R.R.strong = true ∨ R.R.strong = false ∧ n = Piercing.Basis.turn e) := by
    cases st : R.R.strong with
    | true => exact (le_total _ _).imp (fun h => .inl ⟨h,rfl⟩) (fun h => .inl ⟨h,rfl⟩)
    | false => exact orient.imp (fun h => .inr ⟨rfl,h⟩) (fun h => .inr ⟨rfl,h⟩)
  rcases choose with h|h
  · let C : Chart := ⟨e,he,-1,by norm_num,ρ,hp⟩
    refine ⟨C,rfl,rfl,sub C rfl rfl ?_,u,s.first,v,s.second,eu,ev,?_,?_,?_⟩
    · exact h.imp And.right (fun k => by
        change (-1:ℝ) • Piercing.Basis.turn e = n
        rw [neg_one_smul,k.2])
    · change -1*det2 e u ≤ _;linarith
    · change _ ≤ -1*det2 e v
      rw [det_flip e v];linarith
    intro st
    have le := (h.resolve_right (by simp [st])).1
    change ⟪u,e⟫ ≤ 0 ∧ -0.13 ≤ ⟪v,e⟫
    constructor <;> linarith
  let C : Chart := ⟨e,he,1,by norm_num,ρ,hp⟩
  refine ⟨C,rfl,rfl,sub C rfl rfl ?_,v,s.second,u,s.first,ev,eu,?_,?_,?_⟩
  · exact h.imp And.right (fun k => by
      change (1:ℝ) • Piercing.Basis.turn e = n
      rw [one_smul,k.2])
  · change 1*det2 e v ≤ _
    rw [det_flip e v];linarith
  · change _ ≤ 1*det2 e u;linarith
  intro st
  have le := (h.resolve_right (by simp [st])).1
  change ⟪v,e⟫ ≤ 0 ∧ -0.13 ≤ ⟪u,e⟫
  constructor <;> linarith

#print axioms frame_L
end Piercing.Simplified

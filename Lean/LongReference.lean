import GateFill
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Long

def Member {ι : Type} (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (F : Plane → Plane) (u v : Plane) (i : ι) (a : Plane) :=
  0 < d P o (C i)-R i ∧ ‖a‖ = 1 ∧ F (C i) = d P o (C i) • a ∧ InFan u v (-a)

structure Ref {ι : Type} (P : Set Plane) (C : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) (u v : Plane) (i : ι) (a : Plane) (h : ℝ) : Prop where
  member : Member P C R o F u v i a
  ratio : Grid.hstar P o (C i) (R i) ρ = h
  min : ∀ j y, Member P C R o F u v j y → h ≤ Grid.hstar P o (C j) (R j) ρ
  gap : gapK u v ≤ h
  first : |⟪a,u⟫| ≤ h
  second : |⟪a,v⟫| ≤ h
  high : h < 1

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H : ℝ} {F : Plane → Plane} {u v w x a : Plane} {i j : ι}

theorem reference [Finite ι] (s : Hard P C R o ρ B F u v w j x) :
    ∃ i a h, Ref P C R o ρ F u v i a h := by
  let I := {i | ∃ a, Member P C R o F u v i a}
  obtain ⟨k,y,_,hz,hy,ey,fy,_⟩ := s.disk
  have ne : I.Nonempty := ⟨k,y,hz,hy,ey,fy⟩
  obtain ⟨i,⟨a,ha⟩,hm⟩ := (Set.toFinite I).exists_minimalFor
    (fun i => Grid.hstar P o (C i) (R i) ρ) I ne
  let h := Grid.hstar P o (C i) (R i) ρ
  have S := s.supported
  have g := S.minimum
  have D := g.directions S.radial
  have hu := D.units _ S.first
  have hv := D.units _ S.second
  obtain ⟨p,q,r,f⟩ := ha
  have ra : -⟪a,u⟫ ≤ h := Mid.ratio S S.first p r
  have rb : -⟪a,v⟫ ≤ h := Mid.ratio S S.second p r
  have e := fan_positive hu hv (D.nonopp _ S.first _ S.second) f
    (neg_ne_zero.mpr (norm_ne_zero_iff.mp (by rw [q];norm_num)))
  rw [inner_neg_right,inner_add_left,real_inner_comm a u,real_inner_comm a v] at e
  refine ⟨i,a,h,⟨p,q,r,f⟩,rfl,?_,?_,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  · intro l z hl
    exact le_of_not_gt (fun a' => a'.not_ge (hm (show l ∈ I from ⟨z,hl⟩) a'.le))
  · exact (Mid.gap_projection hu hv q rfl f).elim (fun a => a.trans ra) (fun b => b.trans rb)
  have hd : 0 < d P o (C i) := by linarith only [p,g.positive,g.radii i]
  exact (div_lt_one hd).mpr (by linarith only [g.positive,p])

theorem gate (s : Hard P C R o ρ B F u v w j x)
    (hk : gapK u v < 0.13) (ref : Ref P C R o ρ F u v i a h)
    (hh : h ≤ H) (hH : H ≤ 1/2) (dist : 2*ρ ≤ (1-H)*B) :
    ∃ n : Plane, (n = -Grid.turn a ∨ n = Grid.turn a) ∧
      ∀ p ∈ Gate a n H B (15/4*ρ), o+p ∈ P := by
  have S := s.supported
  have g := S.minimum
  have D := g.directions S.radial
  have hu := D.units _ S.first
  have hv := D.units _ S.second
  have hp := g.positive
  have hn := norm_pos_iff.mpr (D.nonopp _ S.first _ S.second)
  have kh := ref.gap.trans hh
  have W := wall_case s hk (by
    linarith only [dist,mul_le_mul_of_nonneg_right kh (hp.trans S.clearance.strict).le])
  have fill : Filled P o u v (15/4*ρ) := by
    intro p hf hl
    apply (g.closed_fan S.radial S.first S.second S.surrounds.1).2 _ hf
    apply hl.trans
    rw [le_div_iff₀ hn]
    unfold gapK at hk
    linarith only [mul_lt_mul_of_pos_right hk hp,hp]
  apply W.gate S.clearance fill hu hv ref.member.2.1 ref.member.2.2.2 _ hH
    (ref.first.trans hh) (ref.second.trans hh)
  unfold gapK at kh
  linarith

#print axioms reference
#print axioms gate
end Piercing.Long

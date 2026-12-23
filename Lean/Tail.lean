import LongCore
open Set
open scoped RealInnerProductSpace
namespace Piercing
open Long

structure Tail (P : Set Plane) {ι : Type} (C : ι → Plane) (R : ι → ℝ)
    (o : Plane) (ρ B : ℝ) (F : Plane → Plane) (u v w : Plane) (j : ι) (x : Plane)
    (i : ι) (a : Plane) (h : ℝ) (e : Plane) : Prop where
  hard : Hard P C R o ρ B F u v w j x
  long : gapK u v < 0.13
  deep : Real.sqrt 2*ρ < B
  localRef : Long.Ref P C R o ρ F u v i a h
  ratios : Grid.hstar P o (C j) (R j) ρ ≤ h
  shallow : B ≤ 2*ρ → 2*ρ^2 < B^2*(1-h)
  unit : ‖e‖ = 1
  sector : InFan u v (-e)
  nearest : o+B • e ∈ frontier P
  angular : 4*ρ < B*(1+3*max (-⟪u,e⟫) (-⟪v,e⟫))
  gate : ∀ H : ℝ, h ≤ H → H ≤ 1/2 → 2*ρ ≤ (1-H)*B →
    ∃ n : Plane, (n = -Grid.turn a ∨ n = Grid.turn a) ∧
      ∀ p ∈ Gate a n H B (15/4*ρ), o+p ∈ P

theorem Hard.tail {ι : Type} [Finite ι] {P : Set Plane} {C : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane}
    (s : Hard P C R o ρ B F u v w j x) (hk : gapK u v < 0.13) :
    ∃ i a h e, Tail P C R o ρ B F u v w j x i a h e := by
  obtain ⟨i,a,h,ref⟩ := Long.reference s
  obtain ⟨e,he,hf,hn,hb⟩ := Long.direction s hk
  exact ⟨i,a,h,e,s,hk,Long.clearance s hk,ref,ref.global s,ref.small s hk,he,hf,hn,hb,
    fun _ lo hi reach => Long.gate s hk ref lo hi reach⟩

def TailOpen : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {C : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane}
    {i : ι} {a : Plane} {h : ℝ} {e : Plane},
    Tail P C R o ρ B F u v w j x i a h e → Pierces (fun i => geoDisk P (C i) (R i)) P 4

theorem exact_iff_tail : ExactFour ↔ TailOpen := by
  rw [exact_iff_long]
  constructor
  · intro h ι _ P C R o ρ B F u v w j x i a y e t
    exact h t.hard t.long
  intro h ι _ P C R o ρ B F u v w j x s hk
  obtain ⟨i,a,y,e,t⟩ := s.tail hk
  exact h t

#print axioms Long.exterior
#print axioms Long.gate_convex
#print axioms Hard.tail
#print axioms exact_iff_tail
end Piercing

import LowPack
open Set
open scoped RealInnerProductSpace
namespace Piercing.Strip

def scale : ℤ := 1000000000000000000
noncomputable abbrev M : ℝ := (scale:ℝ)
theorem positive : 0 < M := by norm_num [M,scale]

structure Tile where
  a : ℤ
  b : ℤ
  L : ℤ
  U : ℤ
  h : ℤ
  x : ℤ
  y : ℤ
  D : ℤ
  l : ℤ
  u : ℤ
  z : ℤ

def Tile.ok (t : Tile) : Bool :=
  let g := t.x^2+t.y^2
  decide (t.b*(scale+3*t.U) ≤ 4*scale^2 ∨ 9*scale^2 ≤ 5*t.a*(scale-t.U) ∨ (
    0 < t.L ∧ t.U ≤ scale ∧ 0 ≤ t.l ∧ 0 ≤ t.u ∧ t.l^2+t.U^2 ≤ scale^2 ∧
    scale^2 ≤ t.u^2+t.L^2 ∧ 0 ≤ t.x ∧ 0 < t.y ∧ scale^2 < g ∧ g < t.a^2 ∧
    g ≤ (2*scale+t.x)^2 ∧ t.x*t.u ≤ t.y*t.L ∧
    (scale ≤ t.x ∨ (t.b*t.u ≤ scale*t.y ∧ scale^2 ≤ scale*t.x+t.a*(scale-t.U)) ∨
      scale*(g-scale^2) ≤ 2*t.a*(t.x*t.L+t.y*t.l-scale^2)) ∧
    0 ≤ t.z ∧ t.z^2 ≤ g-scale^2 ∧ g-scale^2 ≤ (t.z+1)^2 ∧
    t.b*(t.U*(g-t.y*t.z+t.x*scale)+t.u*(t.x*(t.z+1)+t.y*scale)) ≤ 2*scale^2*g))

inductive Tree where
  | leaf (t : Tile)
  | rad (p : ℤ) (left right : Tree)
  | cos (p : ℤ) (left right : Tree)

def Tree.check : Tree → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | .leaf t, a,b,L,U,h => decide (0 < t.a ∧ t.a ≤ a ∧ b ≤ t.b ∧ t.L ≤ L ∧ U ≤ t.U ∧ h = t.h) && t.ok
  | .rad p left right, a,b,L,U,h => left.check a p L U h && right.check p b L U h
  | .cos p left right, a,b,L,U,h => left.check a b p U h && right.check a b L p h

def Tree.Has (t : Tile) : Tree → Prop
  | .leaf s => s = t
  | .rad _ left right | .cos _ left right => left.Has t ∨ right.Has t

structure Fits (t : Tile) (R c h : ℝ) : Prop where
  pos : 0 < (t.a:ℝ)
  a : t.a ≤ M*R
  b : M*R ≤ t.b
  l : t.L ≤ M*c
  u : M*c ≤ t.U
  ratio : t.h ≤ M*h

theorem Tree.locate {s : Tree} {a b L U H : ℤ} {R c h : ℝ} (v : s.check a b L U H = true)
    (ha : a ≤ M*R) (hb : M*R ≤ b) (hl : L ≤ M*c) (hu : M*c ≤ U) (hh : H ≤ M*h) :
    ∃ t, s.Has t ∧ Fits t R c h ∧ t.ok = true := by
  induction s generalizing a b L U with
  | leaf t =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨pos,p,q,r,w,e⟩,v⟩ := v
    rw [e] at hh
    exact ⟨t,rfl,⟨by exact_mod_cast pos,(Int.cast_le.mpr p).trans ha,hb.trans (Int.cast_le.mpr q),
      (Int.cast_le.mpr r).trans hl,hu.trans (Int.cast_le.mpr w),hh⟩,v⟩
  | rad p left right il ir =>
    rw [check,Bool.and_eq_true] at v
    rcases le_total (M*R) (p:ℝ) with x|x
    · obtain ⟨t,g,f⟩ := il v.1 ha x hl hu
      exact ⟨t,Or.inl g,f⟩
    obtain ⟨t,g,f⟩ := ir v.2 x hb hl hu
    exact ⟨t,Or.inr g,f⟩
  | cos p left right il ir =>
    rw [check,Bool.and_eq_true] at v
    rcases le_total (p:ℝ) (M*c) with x|x
    · obtain ⟨t,g,f⟩ := il v.1 ha hb x hu
      exact ⟨t,Or.inl g,f⟩
    obtain ⟨t,g,f⟩ := ir v.2 ha hb hl x
    exact ⟨t,Or.inr g,f⟩

#print axioms Tree.locate
end Piercing.Strip


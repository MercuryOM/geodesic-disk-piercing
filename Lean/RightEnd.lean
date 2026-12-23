import RightCounter
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}
variable {g : Plane} {i' : ι}

open Strip (un Fits Catalog)

structure Params (t : Strip.Tile) (R C S h l c U : ℝ) : Prop where
  fits : Fits t R C h
  lo : 1.4 < R
  hi : R < 4
  cp : 0 < C
  sp : 0 ≤ S
  unit : C^2+S^2 = 1
  start : 4 < R*(1+3*C)
  cap : R*(1-C) < 1.8
  hp : 0 ≤ h
  pos : 0 < l
  east : 0 ≤ c
  north : 0 < U
  dir : c^2+U^2 = 1
  x : l*c = un t.x
  y : l*U = un t.y

def Closed (t : Strip.Tile) : Prop :=
  ∀ {R C S h l c f : ℝ}, Params t R C S h l c f → ¬ Counter R C S h l c f

def ScalarOpen : Prop := ∀ t, Catalog t → Closed t

theorem from_last (last : Last P A radii o ρ B F u w x i y k a h j R C S) :
    ∃ t l c f, Catalog t ∧ Params t R C S h l c f ∧ Counter R C S h l c f := by
  obtain ⟨m,v,σ,pair,d⟩ := choose last
  have rp : 1 ≤ R := by linarith only [last.lo]
  have run {l c U : ℝ} (o' : Offer R C S l c U) : Counter R C S h l c U := by
    obtain ⟨e,n,shot⟩ := shoot d o' (zero_le_one.trans rp)
    exact counter last pair d shot
  rcases last.position with ⟨b,t,cat,fits,ok,p⟩|⟨b,l,up⟩
  · obtain ⟨xh,ang⟩ := bounds (tight cat) ok fits (zero_lt_one.trans_le rp) last.cpos.le
      last.spos last.circle last.bound b
    obtain ⟨l,c,f,w,x,y⟩ := standard p last.circle rp last.cpos.le b xh ang
    exact ⟨t,l,c,f,cat,⟨fits,last.lo,last.hi,last.cpos,last.spos,last.circle,last.bound,b,
      (abs_nonneg _).trans last.localRef.first,w.len,w.east,w.north,w.unit,x,y⟩,run w⟩
  exact (vertical_false (run (tall up last.circle rp last.cpos b)) up last.ratios_local).elim

theorem exact_of_scalar (h : ScalarOpen) : ExactFour := by
  apply exact_iff_last.mpr
  intro ι _ P A radii o ρ B F u w x i y k a z j R C S last
  obtain ⟨t,l,c,f,cat,params,bad⟩ := from_last last
  exact (h t cat params bad).elim

#print axioms from_last
#print axioms exact_of_scalar
end Piercing.Right

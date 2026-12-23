import StripTree
namespace Piercing.Cells
open Strip (scale Tile Tree)

structure Row where
  s : ℤ
  S : ℤ
  u : ℤ
  c : ℤ
  v : ℤ
  f : ℤ
  P : ℤ
  D : ℤ
  T : ℤ
  a : ℤ
  b : ℤ
  start : ℤ

def baseOK (t : Tile) (p : Row) : Bool :=
  let g := t.x^2+t.y^2
  decide (scale ≤ t.a ∧ t.a ≤ t.b ∧ 0 ≤ t.L ∧ t.U ≤ scale ∧ 0 ≤ t.u ∧
    scale^2 ≤ t.L^2+t.u^2 ∧ 0 ≤ t.x ∧ 0 < t.y ∧ 0 ≤ t.h ∧
    scale < p.s ∧ p.s ≤ p.S ∧ p.s^2 ≤ g ∧ g ≤ p.S^2 ∧
    0 ≤ p.u ∧ p.u*p.S ≤ scale*t.x ∧ scale*t.x ≤ p.c*p.s ∧ p.c ≤ scale ∧
    0 ≤ p.v ∧ p.v*p.S ≤ scale*t.y ∧ scale*t.y ≤ p.f*p.s ∧
    0 ≤ p.P ∧ p.P ≤ t.b ∧ (p.P = t.b ∨ t.b*(p.c*t.U+p.f*t.u) ≤ scale^2*p.P))

def test (t : Tile) (p : Row) (d : ℤ) : Bool :=
  let K := 2*(d+t.b-scale)
  let a := 2*p.P-p.S
  let b := 2*p.P-p.s
  let M := t.b^2+(t.b-scale)*(2*d+t.b-scale)-a*p.P
  decide (0 < d ∧ 0 ≤ K ∧ a^2 ≤ K^2 ∧ b^2 ≤ K^2 ∧
    (M ≤ 0 ∨ M^2 ≤ (K^2-max (a^2) (b^2))*(t.b^2-p.P^2)))

def direct (t : Tile) (p : Row) : Bool :=
  decide (p.D ≤ t.a ∧ p.D*(scale-t.h) ≤ scale^2) && test t p p.D

def lines (t : Tile) (p : Row) : Bool :=
  decide (0 ≤ p.b ∧ p.a = p.b-p.c ∧ p.b*(p.S-scale) ≤ scale*(scale-p.c) ∧
    (p.T = 0 ∨ (0 < p.T ∧ p.T ≤ p.s ∧ p.T ≤ p.P ∧
      (p.S-scale+t.b)^2-t.b^2 ≤ 2*p.T*(p.S-scale+t.b-p.P))) ∧
    0 ≤ p.start ∧ (p.start ≤ p.a ∨ (0 < p.T ∧ p.start*p.T ≤ scale*(p.s-p.T))))

def remote (t : Tile) (p : Row) : Bool :=
  test t p t.a || decide ((p.S*scale ≤ 2*t.a*p.a ∧ scale^2 ≤ p.s*p.b) ∨
    (0 < p.T ∧ p.S*p.T ≤ 2*t.a*(p.s-p.T)))

inductive Mesh where
  | splitU (m : ℤ) (a b : Mesh)
  | splitZ (m : ℤ) (a b : Mesh)
  | clip (m : ℤ) (a : Mesh)
  | empty
  | plain (v V b : ℤ)
  | steep (v V b q g : ℤ)

def roots (l h v V : ℤ) : Bool :=
  decide (0 ≤ l ∧ h ≤ scale ∧ 0 ≤ v ∧ 0 ≤ V ∧ v^2+h^2 ≤ scale^2 ∧ scale^2 ≤ V^2+l^2)

def rate (t : Tile) (p : Row) (l h v V b : ℤ) : Bool :=
  decide (b ≤ scale ∧ (scale-t.h ≤ b ∨ scale^2-(p.u*l-p.f*V) ≤ scale*b ∨
    scale^2+(p.c*h-p.v*v) ≤ scale*b))

def check (t : Tile) (p : Row) (l b i : ℤ) : Bool :=
  decide ((t.x^2+t.y^2-i^2)*b ≤ 2*(p.s*l-i*scale)*(scale+i))

def close (t : Tile) (p : Row) (l a z b : ℤ) : Bool :=
  decide (0 ≤ a ∧ z ≤ scale ∧ b ≤ scale) &&
    (decide (b ≤ 0 ∨ (p.D+a)*b ≤ scale*(scale+a)) || (check t p l b a && check t p l b z))

def height (t : Tile) (p : Row) (l h a z v V b q g : ℤ) : Bool :=
  let X := p.c*h-p.v*v
  let Y := p.f*h+p.c*V
  let J := t.b*t.U-scale*(scale+a)
  let K := t.a*t.L-scale*(scale+z)
  let den := scale^2*t.a^2-max (K^2) (J^2)
  decide (0 < b ∧ 0 ≤ g ∧
    t.b*t.u*b ≤ (p.v*l+p.u*v)*(scale+a) ∧
    max (t.L*X) (t.U*X)+t.u*Y ≤ scale^2*q ∧
    0 < den ∧ 2*(J+max (t.a*q) (t.b*q))*(scale+z)*scale^2 ≤ den*g)

def accept (t : Tile) (p : Row) : Mesh → ℤ → ℤ → ℤ → ℤ → Bool
  | .splitU m x y,l,h,a,z => accept t p x l m a z && accept t p y m h a z
  | .splitZ m x y,l,h,a,z => accept t p x l h a m && accept t p y l h m z
  | .clip m x,l,h,a,_ => decide (0 < p.b ∧ (h-p.a)*scale ≤ p.b*m ∨
      0 < p.T ∧ p.T*h ≤ scale*(p.s-p.T+m)) && accept t p x l h a m
  | .empty,l,h,a,z => decide (h < l ∨ z < a)
  | .plain v V b,l,h,a,z => roots l h v V && rate t p l h v V b && close t p l a z b
  | .steep v V b q g,l,h,a,z => roots l h v V && rate t p l h v V b &&
      height t p l h a z v V b q g && close t p l a z g

def proveRow (t : Tile) (p : Row) (m : Mesh) :=
  decide (t.b*(scale+3*t.U) ≤ 4*scale^2 ∨ 9*scale^2 ≤ 5*t.a*(scale-t.U)) ||
    (baseOK t p && (direct t p || (lines t p &&
      (decide (scale < p.start) || (remote t p && (decide (t.b ≤ p.D) || test t p p.D) &&
        accept t p m p.start scale 0 scale)))))

inductive Book where
  | fork (x y : Book)
  | item (p : Row) (m : Mesh)

def stamp : Tree → Book → Bool
  | .leaf t,.item p m => proveRow t p m
  | .rad _ a b,.fork x y | .cos _ a b,.fork x y => stamp a x && stamp b y
  | _,_ => false

end Piercing.Cells

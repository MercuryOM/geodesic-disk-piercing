import Hard
namespace Piercing.Fix
open Grid (base M Cut ends need Fits Accept interpolate base_pos)
structure Row where
  K : ℤ
  T : ℤ
  S : ℤ
  F : ℤ
  G : ℤ
  V : ℤ
  W : ℤ
  A : ℤ
  L : ℤ
  c : ℤ
  t : ℤ
  rad : ℤ
  site : Fin 4 → ℤ × ℤ

structure Box where
  w : ℤ
  y : ℤ
  Y : ℤ
  D : ℤ
  J : ℤ
  Z : ℤ
  B : ℤ
  far : ℕ
  cuts : List Cut

def index : ℕ → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 3

def Box.lo (b : Box) (pos : Bool) := if pos then b.y else -b.Y
def Box.hi (b : Box) (pos : Bool) := if pos then b.Y else -b.y

def Box.valid (r : Row) (b : Box) (pos : Bool) (x : ℤ) : Bool :=
  let h := b.hi pos
  decide (x ≤ b.w ∧ 0 ≤ b.y ∧ 0 ≤ b.Y ∧
    b.y^2+x^2 ≤ base^2 ∧ b.y^2+b.w^2 ≤ base^2 ∧
    (base^2 ≤ b.Y^2 ∨ (0 ≤ x ∧ base^2 ≤ b.Y^2+x^2) ∨ (b.w ≤ 0 ∧ base^2 ≤ b.Y^2+b.w^2)) ∧
    (base ≤ b.D ∨ max (b.w*r.F) (b.w*r.G)+max (h*r.V) (h*r.W) ≤ base*b.D) ∧
    0 ≤ b.J ∧ b.J ≤ base ∧ (b.J = 0 ∨ base*b.J ≤ r.S*b.y+min (x*r.K) (x*r.T)) ∧
    b.Z^2+b.D^2 ≤ base^2 ∧ base ≤ b.B ∧
    -(b.B*min (x*r.K) (x*r.T)) ≤ base^3 ∧
    b.B*(max (b.w*r.t) (b.w*(r.t+1))+r.c*b.Y) ≤ r.rad*base^2)

def pair (r : Row) (b : Box) (pos : Bool) (x : ℤ) (i : ℕ) :=
  let (a,d) := r.site (index i)
  (min (x*a) (b.w*a)+min (b.lo pos*d) (b.hi pos*d),a^2+d^2)

def test (r : Row) (b : Box) (pos : Bool) (x l : ℤ) (c : Cut) : Bool :=
  let (p,k) := pair r b pos x c.site
  let check := ends l c.stop p k
  match c.kind with
  | 0 => check b.J (base^2)
  | 1 => check base (-(base^2))
  | 2 => check base 0 && check r.L (base^2)
  | _ => decide (c.P^2+c.Q^2 ≤ base^2 ∧
      base*(c.C+r.A*base) ≤ c.Q*r.A*b.Z-c.P*r.A*b.D) && check c.P c.C

def rays (r : Row) (b : Box) (pos : Bool) (x l : ℤ) : List Cut → Bool
  | [] => false
  | c :: cs => test r b pos x l c && (decide (b.B ≤ c.stop) || rays r b pos x c.stop cs)

def farTest (r : Row) (b : Box) (pos : Bool) (x : ℤ) : Bool :=
  let (p,k) := pair r b pos x b.far
  decide (need b.B p k ≤ (b.B*base-min (base^2) (r.A*(base+b.D)))^2)

def boxes (r : Row) (pos : Bool) (x : ℤ) : List Box → Bool
  | [] => false
  | b :: bs => b.valid r pos x && farTest r b pos x && rays r b pos x 0 b.cuts &&
    (decide (base ≤ b.w) || boxes r pos b.w bs)

def certified (r : Row) (a b : List Box) : Bool :=
  decide (∀ i, (r.site i).1^2+(r.site i).2^2 ≤ (3*base)^2) &&
    boxes r true (-base) a && boxes r false (-base) b

def Verified (r : Row) := ∃ a b, certified r a b = true
end Piercing.Fix

import Tail
namespace Piercing.Low
open Grid (base M Cut ends need Fits Accept interpolate base_pos)
structure Row where
  rad : ℤ
  L : ℤ
  H : ℤ
  T : ℤ
  A : ℤ
  W : ℤ
  strong : Bool
  site : Fin 4 → ℤ × ℤ

structure Box where
  w : ℤ
  y : ℤ
  Y : ℤ
  L : ℤ
  N : ℤ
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

def dual (r : Row) (b : Box) (x y : ℤ) : Prop :=
  0 ≤ r.rad*base+b.N*y ∧ base^2*(b.B^2+b.N^2)+2*base*b.B*b.N*x ≤ (r.rad*base+b.N*y)^2

instance (r : Row) (b : Box) (x y : ℤ) : Decidable (dual r b x y) := by unfold dual; infer_instance

def Box.valid (r : Row) (b : Box) (pos : Bool) (x : ℤ) : Bool :=
  decide (x ≤ b.w ∧ 0 ≤ b.y ∧ 0 ≤ b.Y ∧
    b.y^2+x^2 ≤ base^2 ∧ b.y^2+b.w^2 ≤ base^2 ∧
    (base^2 ≤ b.Y^2 ∨ (0 ≤ x ∧ base^2 ≤ b.Y^2+x^2) ∨ (b.w ≤ 0 ∧ base^2 ≤ b.Y^2+b.w^2)) ∧
    (b.L = 0 ∨ (r.H ≤ x ∧ b.L = r.L)) ∧
    0 ≤ b.J ∧ b.J ≤ base ∧ (b.J = 0 ∨ base*b.J ≤ r.T*b.y-max (-x) b.w*r.H ∨
      (r.strong = true ∧ base*b.J ≤ r.T*b.y ∧
        ((0 ≤ x ∧ 0 ≤ b.lo pos) ∨ (b.w ≤ 0 ∧ b.hi pos ≤ 0 ∧ 1000*b.J ≤ 991*b.y+130*x)))) ∧
    b.Z^2+b.w^2 ≤ base^2 ∧ base ≤ b.B ∧ 4*b.B ≤ max (15*base) (4*r.rad) ∧ 0 ≤ b.N ∧
    (dual r b b.w (-r.H) ∨ (r.strong = false ∧ dual r b (b.hi pos) r.W)))

def pair (r : Row) (b : Box) (pos : Bool) (x : ℤ) (i : ℕ) :=
  let (a,d) := r.site (index i)
  (min (x*a) (b.w*a)+min (b.lo pos*d) (b.hi pos*d),a^2+d^2)

def test (r : Row) (b : Box) (pos : Bool) (x l : ℤ) (c : Cut) : Bool :=
  let (p,k) := pair r b pos x c.site
  let check := ends l c.stop p k
  match c.kind with
  | 0 => check b.J (base^2)
  | 1 => check base (-(base^2))
  | 2 => check base 0 && check b.L (base^2)
  | _ => decide (c.P^2+c.Q^2 ≤ base^2 ∧
      base*(c.C+r.A*base) ≤ c.Q*r.A*b.Z-c.P*r.A*b.w) && check c.P c.C

def rays (r : Row) (b : Box) (pos : Bool) (x l : ℤ) : List Cut → Bool
  | [] => false
  | c :: cs => test r b pos x l c && (decide (b.B ≤ c.stop) || rays r b pos x c.stop cs)

def farTest (r : Row) (b : Box) (pos : Bool) (x : ℤ) : Bool :=
  let (p,k) := pair r b pos x b.far
  decide (need b.B p k ≤ (b.B*base-min (base^2) (r.A*(base+b.w)))^2)

def boxes (r : Row) (pos : Bool) (x : ℤ) : List Box → Bool
  | [] => false
  | b :: bs => b.valid r pos x && farTest r b pos x && rays r b pos x 0 b.cuts &&
    (decide (base ≤ b.w) || boxes r pos b.w bs)

def certified (r : Row) (a b : List Box) : Bool :=
  decide (∀ i, (r.site i).1^2+(r.site i).2^2 ≤ r.rad^2 ∧ 4*((r.site i).1^2+(r.site i).2^2) ≤ 4*(3*base)^2) &&
    boxes r true (-base) a && boxes r false (-base) b

def Verified (r : Row) := ∃ a b, certified r a b = true
end Piercing.Low

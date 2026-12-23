import Radius3
import Virtual
namespace Piercing.Grid
def base : ℤ := 1000000000000
noncomputable abbrev M : ℝ := (base : ℝ)
theorem base_pos : 0 < M := by norm_num [M,base]

structure Row where
  L : ℤ
  U : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  e : ℤ
  K : ℤ
  A : ℤ
  T : ℤ

structure Cut where
  stop : ℤ
  site : ℕ
  kind : ℕ
  P : ℤ
  C : ℤ
  Q : ℤ

structure Box where
  w : ℤ
  V : ℤ
  Y : ℤ
  J : ℤ
  Z : ℤ
  far : ℕ
  cuts : List Cut

def Row.valid (r : Row) : Bool := decide
  (0 ≤ r.L ∧ r.L ≤ r.U ∧ r.U < base ∧ 0 ≤ r.a ∧ 0 ≤ r.b ∧ 0 ≤ r.c ∧ 0 ≤ r.e ∧
    base ≤ r.K ∧ r.a^2 ≤ r.K^2 ∧ r.b^2 ≤ r.K^2 ∧ r.c^2+r.e^2 ≤ r.K^2 ∧
    0 < r.A ∧ base^2 ≤ r.A*(base-r.U) ∧ 0 ≤ r.T ∧ r.T^2 ≤ base^2-r.U^2)

def Box.valid (r : Row) (b : Box) (x : ℤ) : Bool := decide
  (x ≤ b.w ∧ -b.V ≤ x ∧ b.w ≤ b.V ∧ 0 ≤ b.Y ∧ b.Y^2 ≤ base^2-b.V^2 ∧
    0 ≤ b.J ∧ b.J ≤ base ∧ (b.J = 0 ∨ base*b.J ≤ b.Y*r.T - b.V*r.U) ∧
    0 ≤ b.Z ∧ b.Z^2 ≤ base^2-b.w^2)

def pair (r : Row) (b : Box) (x : ℤ) : ℕ → ℤ × ℤ
  | 0 => (-r.a*b.w,r.a^2)
  | 1 => (r.b*x,r.b^2)
  | _ => (r.c*x+r.e*b.Y,r.c^2+r.e^2)

def need (d p k : ℤ) := base^2*(d^2+k)-2*d*base*p

def endpoint (d p k P C : ℤ) : Bool :=
  decide (0 ≤ P*d+C ∧ need d p k ≤ (P*d+C)^2)

def ends (l h p k P C : ℤ) : Bool := endpoint l p k P C && endpoint h p k P C

def test (r : Row) (b : Box) (x l : ℤ) (c : Cut) : Bool :=
  let p := (pair r b x c.site).1
  let k := (pair r b x c.site).2
  let check := ends l c.stop p k
  decide (l ≤ c.stop) &&
  match c.kind with
  | 0 => check b.J (base^2)
  | 1 => check base (-(base^2))
  | 2 => check base 0 && check r.L (base^2)
  | _ => decide (c.P^2+c.Q^2 ≤ base^2 ∧
      base*(c.C+r.A*base) ≤ c.Q*r.A*b.Z-c.P*r.A*b.w) && check c.P c.C

def rays (r : Row) (b : Box) (x l : ℤ) : List Cut → Bool
  | [] => false
  | c :: cs => test r b x l c && (decide (r.K ≤ c.stop) || rays r b x c.stop cs)

def farTest (r : Row) (b : Box) (x : ℤ) : Bool :=
  let p := (pair r b x b.far).1
  let k := (pair r b x b.far).2
  decide (need r.K p k ≤ (r.K*base-min (base^2) (r.A*(base+b.w)))^2)

def boxes (r : Row) (x : ℤ) : List Box → Bool
  | [] => false
  | b :: bs => b.valid r x && farTest r b x && rays r b x 0 b.cuts && (decide (base ≤ b.w) || boxes r b.w bs)

def certified (r : Row) (bs : List Box) : Bool := r.valid && boxes r (-base) bs
end Piercing.Grid

import RateEdge
namespace Piercing.Simplified
noncomputable section
structure Profile where
  L : ℝ
  H : ℝ
  T : ℝ
  A : ℝ
  strong : Bool
  ext : Bool
  tri : Bool

def pow2 (p q x y : ℝ) := (x-p)^2+(y-q)^2

namespace Profile
variable (R : Profile)
def support (x y w : ℝ) (up : Bool) :=
  let a := if R.tri then 1/4 else R.H
  let b := if R.tri then 1/3 else if up && R.strong then 0 else -R.H
  let s := if up then R.T else -R.T
  w ≤ 1+a*x+s*y ∧ w ≤ 1+b*x+s*y

def west (p q x y w : ℝ) :=
  let a := if R.tri then (0.956:ℝ) else 1
  let b := if R.tri then (0.292:ℝ) else 0
  let g := -(p^2+q^2)/(2*R.A)
  w ≤ g+(p/R.A-1)*x+(q/R.A)*y ∧
  w ≤ g+(p/R.A-a)*x+(q/R.A-b)*y ∧
  w ≤ g+(p/R.A-1)*x+(q/R.A-b)*y ∧
  w ≤ g+(p/R.A-a)*x+(q/R.A)*y

def Cover (p q x y : ℝ) :=
  let w := len (x-p) (y-q)
  R.support x y w true ∨ R.support x y w false ∨
  w ≤ (-(p^2+q^2+1)/2)+p*x+q*y ∨ R.west p q x y w ∨ w ≤ 1 ∨
  (R.ext = true ∧ R.strong = true ∧ x ≤ 0 ∧ y ≤ 0 ∧
    w ≤ 1+0*x+(-R.T)*y ∧ w ≤ 1+0.13*x+(-0.991)*y) ∨
  (R.tri = false ∧ (R.ext = false ∨ 0 ≤ x) ∧ w ≤ min (len x y) (1+R.L*len x y))

def PairOK (p q a b c d e f : ℝ) :=
  ∀ x y, pow2 p q x y = pow2 a b x y →
    pow2 p q x y ≤ pow2 c d x y → pow2 p q x y ≤ pow2 e f x y → R.Cover p q x y

theorem at_rate {s : Line2} {p q t : ℝ} (nt : R.tri = false)
    (side : R.ext = false ∨ 0 ≤ s.xAt t) (rate : s.AtRate p q R.L t) :
    R.Cover p q (s.xAt t) (s.yAt t) := by
  right;right;right;right;right;right
  exact ⟨nt,side,by simpa only [Line2.AtRate,Line2.distAt,sub_zero] using rate⟩

end Profile
end
end Piercing.Simplified

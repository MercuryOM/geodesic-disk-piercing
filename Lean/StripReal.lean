import StripTree
open Set
open scoped RealInnerProductSpace
namespace Piercing.Strip

noncomputable section
def un (x : ℤ) := (x:ℝ)/M
theorem scale_un (x : ℤ) : (x:ℝ) = M*un x := (mul_div_cancel₀ _ positive.ne').symm

def Rect (a b L U l u x y z : ℝ) : Prop :=
  let g := x^2+y^2
  0 < L ∧ U ≤ 1 ∧ 0 ≤ l ∧ 0 ≤ u ∧ l^2+U^2 ≤ 1 ∧ 1 ≤ u^2+L^2 ∧
  0 ≤ x ∧ 0 < y ∧ 1 < g ∧ g < a^2 ∧ g ≤ (2+x)^2 ∧ x*u ≤ y*L ∧
  (1 ≤ x ∨ (b*u ≤ y ∧ 1 ≤ x+a*(1-U)) ∨
    g-1 ≤ 2*a*(x*L+y*l-1)) ∧
  0 ≤ z ∧ z^2 ≤ g-1 ∧ g-1 ≤ (z+1/M)^2 ∧
  b*(U*(g-y*z+x)+u*(x*(z+1/M)+y)) ≤ 2*g

set_option maxHeartbeats 2000000 in
theorem rect {t : Tile} (ok : t.ok = true) :
    un t.b*(1+3*un t.U) ≤ 4 ∨ 9 ≤ 5*un t.a*(1-un t.U) ∨
    Rect (un t.a) (un t.b) (un t.L) (un t.U) (un t.l) (un t.u)
      (un t.x) (un t.y) (un t.z) := by
  let g := (t.x:ℝ)^2+(t.y:ℝ)^2
  have p : (t.b:ℝ)*(M+3*t.U) ≤ 4*M^2 ∨ 9*M^2 ≤ 5*(t.a:ℝ)*(M-t.U) ∨ (
    0 < (t.L:ℝ) ∧ (t.U:ℝ) ≤ M ∧ 0 ≤ (t.l:ℝ) ∧ 0 ≤ (t.u:ℝ) ∧ (t.l:ℝ)^2+(t.U:ℝ)^2 ≤ M^2 ∧
    M^2 ≤ (t.u:ℝ)^2+(t.L:ℝ)^2 ∧ 0 ≤ (t.x:ℝ) ∧ 0 < (t.y:ℝ) ∧ M^2 < g ∧ g < (t.a:ℝ)^2 ∧
    g ≤ (2*M+t.x)^2 ∧ (t.x:ℝ)*t.u ≤ (t.y:ℝ)*t.L ∧
    (M ≤ (t.x:ℝ) ∨ ((t.b:ℝ)*t.u ≤ M*t.y ∧ M^2 ≤ M*t.x+(t.a:ℝ)*(M-t.U)) ∨
      M*(g-M^2) ≤ 2*(t.a:ℝ)*((t.x:ℝ)*t.L+(t.y:ℝ)*t.l-M^2)) ∧
    0 ≤ (t.z:ℝ) ∧ (t.z:ℝ)^2 ≤ g-M^2 ∧ g-M^2 ≤ ((t.z:ℝ)+1)^2 ∧
    (t.b:ℝ)*((t.U:ℝ)*(g-(t.y:ℝ)*t.z+(t.x:ℝ)*M)+(t.u:ℝ)*((t.x:ℝ)*((t.z:ℝ)+1)+(t.y:ℝ)*M)) ≤ 2*M^2*g) := by
    unfold Tile.ok at ok
    unfold g M
    exact_mod_cast of_decide_eq_true ok
  have mp := positive
  unfold un Rect
  dsimp only [g] at p ⊢
  rcases p with p|p|⟨a,b,c,d,e,f,i,j,k,l,m,n,o,q,r,s,w⟩
  · left;field_simp;linarith only [p]
  · right;left;field_simp;linarith only [p]
  right;right
  refine ⟨by positivity,?_,by positivity,by positivity,?_,?_,by positivity,by positivity,?_,?_,?_,?_,?_,
    by positivity,?_,?_,?_⟩
  · exact (div_le_one mp).mpr b
  · field_simp;linarith only [e]
  · field_simp;linarith only [f]
  · field_simp;linarith only [k]
  · field_simp;linarith only [l]
  · field_simp;linarith only [m]
  · field_simp;linarith only [n]
  · rcases o with o|⟨o,y⟩|o
    · exact Or.inl ((one_le_div mp).mpr o)
    · right;left;constructor
      · field_simp;linarith only [o]
      field_simp;linarith only [y]
    right;right;field_simp;linarith only [o]
  · field_simp;linarith only [r]
  · field_simp;linarith only [s]
  field_simp
  linarith only [w]

#print axioms rect
end
end Piercing.Strip


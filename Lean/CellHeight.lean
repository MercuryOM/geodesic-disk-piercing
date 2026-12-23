import CellWindow
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}
variable {i j a b v w q g : ℤ}

variable {e : ℤ}

structure High (t : Tile) (p : Row) (i j a e v w b q g : ℤ) (den inc : ℝ) : Prop where
  bp : 0 < un b
  gp : 0 ≤ un g
  up : un t.b*un t.u*un b ≤ (un p.v*un i+un p.u*un v)*(1+un a)
  ql : un t.L*xHi p j v+un t.u*yHi p j w ≤ un q
  qh : un t.U*xHi p j v+un t.u*yHi p j w ≤ un q
  dp : 0 < den
  kl : den ≤ un t.a^2-(un t.a*un t.L-1-un e)^2
  jh : den ≤ un t.a^2-(un t.b*un t.U-1-un a)^2
  il : un t.a*un q ≤ inc
  ih : un t.b*un q ≤ inc
  result : 2*(un t.b*un t.U-1-un a+inc)*(1+un e) ≤ den*un g

set_option maxHeartbeats 2500000 in
theorem decode_high (ok : height t p i j a e v w b q g = true) :
    ∃ den inc, High t p i j a e v w b q g den inc := by
  let X := (p.c:ℝ)*j-(p.v:ℝ)*v
  let Y := (p.f:ℝ)*j+(p.c:ℝ)*w
  let J := (t.b:ℝ)*t.U-M*(M+a)
  let K := (t.a:ℝ)*t.L-M*(M+e)
  let den := M^2*(t.a:ℝ)^2-max (K^2) (J^2)
  let inc := max ((t.a:ℝ)*q) ((t.b:ℝ)*q)
  have z : 0 < (b:ℝ) ∧ 0 ≤ (g:ℝ) ∧
      (t.b:ℝ)*t.u*b ≤ ((p.v:ℝ)*i+(p.u:ℝ)*v)*(M+a) ∧
      max ((t.L:ℝ)*X) ((t.U:ℝ)*X)+(t.u:ℝ)*Y ≤ M^2*q ∧
      0 < den ∧ 2*(J+inc)*(M+e)*M^2 ≤ den*g := by
    unfold height at ok
    unfold den inc K J X Y M
    exact_mod_cast of_decide_eq_true ok
  obtain ⟨bp,gp,up,hi,dp,ans⟩ := z
  have mp := positive
  have ql := (add_le_add_left (le_max_left ((t.L:ℝ)*X) ((t.U:ℝ)*X)) ((t.u:ℝ)*Y))
  have qh := (add_le_add_left (le_max_right ((t.L:ℝ)*X) ((t.U:ℝ)*X)) ((t.u:ℝ)*Y))
  have kl : den ≤ M^2*(t.a:ℝ)^2-K^2 := sub_le_sub_left (le_max_left _ _) _
  have jh : den ≤ M^2*(t.a:ℝ)^2-J^2 := sub_le_sub_left (le_max_right _ _) _
  have il : (t.a:ℝ)*q ≤ inc := le_max_left _ _
  have ih : (t.b:ℝ)*q ≤ inc := le_max_right _ _
  unfold X Y at ql qh hi
  unfold K at kl
  unfold J at jh ans
  refine ⟨den/M^4,inc/M^2,div_pos bp mp,div_nonneg gp mp.le,?_,?_,?_,
    div_pos dp (pow_pos mp _),?_,?_,?_,?_,?_⟩
  · unfold un;field_simp;linarith only [up]
  · unfold xHi yHi un;field_simp;linarith only [hi,ql]
  · unfold xHi yHi un;field_simp;linarith only [hi,qh]
  · unfold un;field_simp;linarith only [kl]
  · unfold un;field_simp;linarith only [jh]
  · unfold un;field_simp;linarith only [il]
  · unfold un;field_simp;linarith only [ih]
  unfold un;field_simp;linarith only [ans]

#print axioms decode_high
end Piercing.Cells

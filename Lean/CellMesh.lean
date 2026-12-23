import CellSteep
import CellClose
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}
variable {i j a b v w q g : ℤ}

variable {e : ℤ}

theorem clip (s : Restrictions p U z) (hi : U ≤ un j)
    (ok : 0 < p.b ∧ (j-p.a)*scale ≤ p.b*g ∨ 0 < p.T ∧ p.T*j ≤ scale*(p.s-p.T+g)) :
    z ≤ un g := by
  have mp := positive
  have e : 0 < (p.b:ℝ) ∧ ((j:ℝ)-p.a)*M ≤ (p.b:ℝ)*g ∨
      0 < (p.T:ℝ) ∧ (p.T:ℝ)*j ≤ M*((p.s:ℝ)-p.T+g) := by unfold M;exact_mod_cast ok
  rcases e with ⟨bp,y⟩|⟨tp,y⟩
  · have h : un j-un p.a ≤ un p.b*un g := by unfold un;field_simp;linarith only [y]
    apply le_of_mul_le_mul_left _ (show 0 < un p.b from div_pos bp mp)
    linarith only [h,hi,s.line]
  have a0 : 0 < un p.T := div_pos tp mp
  have h : un p.T*un j ≤ un p.s-un p.T+un g := by unfold un;field_simp;linarith only [y]
  linarith only [h,mul_le_mul_of_nonneg_left hi a0.le,s.cap a0]

set_option maxHeartbeats 1600000 in
theorem mesh (s : Local t p R C S h l c f d z U V X Y) {m : Mesh}
    (g : accept t p m i j a e = true)
    (lo : un i ≤ U) (hi : U ≤ un j) (rl : un a ≤ z) (rh : z ≤ un e) : False := by
  induction m generalizing i j a e with
  | splitU mid left right il ir =>
    rw [accept,Bool.and_eq_true] at g
    rcases le_total U (un mid) with w|w
    · exact il g.1 lo w rl rh
    exact ir g.2 w hi rl rh
  | splitZ mid left right il ir =>
    rw [accept,Bool.and_eq_true] at g
    rcases le_total z (un mid) with w|w
    · exact il g.1 lo hi rl w
    exact ir g.2 lo hi w rh
  | clip mid x ih =>
    rw [accept,Bool.and_eq_true,decide_eq_true_eq] at g
    exact ih g.2 lo hi rl (clip s.limits hi g.1)
  | empty =>
    rw [accept,decide_eq_true_eq] at g
    have u {x y : ℤ} (a : x < y) : un x < un y :=
      (div_lt_div_iff_of_pos_right positive).mpr (by exact_mod_cast a)
    exact g.elim (fun p => (u p).not_ge (lo.trans hi)) (fun p => (u p).not_ge (rl.trans rh))
  | plain v V b =>
    simp only [accept,Bool.and_eq_true] at g
    have win := window s lo hi g.1.1
    exact finish s rl rh win.ip lo g.2 (basic s win g.1.2)
  | steep v V b q r =>
    simp only [accept,Bool.and_eq_true] at g
    have win := window s lo hi g.1.1.1
    exact finish s rl rh win.ip lo g.2 (steep s win rl rh (basic s win g.1.1.2) g.1.2)

#print axioms mesh
end Piercing.Cells

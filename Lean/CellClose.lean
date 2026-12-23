import CellRemote
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}
variable {i j a b v w q g : ℤ}


theorem endpoint (s : Fit t p R C S h l c f)
    (r : check t p i b a = true) :
    0 ≤ Prune.Check l (un p.s*un i/l) 1 (un b) (un a) := by
  have k : ((t.x:ℝ)^2+(t.y:ℝ)^2-(a:ℝ)^2)*b ≤
      2*((p.s:ℝ)*i-(a:ℝ)*M)*(M+a) := by
    unfold check at r;unfold M;exact_mod_cast of_decide_eq_true r
  have mp := positive
  have eq : l^2 = un t.x^2+un t.y^2 := by
    rw [← s.x,← s.y];linear_combination -l^2*s.dir
  unfold Prune.Check
  rw [mul_div_cancel₀ _ s.pos.ne',eq]
  unfold un
  field_simp
  linarith only [k]

theorem finish (s : Local t p R C S h l c f d z U V X Y)
    (rl : un a ≤ z) (rh : z ≤ un j) (ip : 0 ≤ un i) (lo : un i ≤ U)
    (g : close t p i a j b = true) (bd : 1+z ≤ d*un b) : False := by
  rw [close,Bool.and_eq_true,Bool.or_eq_true] at g
  have mp := positive
  have bp := pos_of_mul_pos_right ((add_pos one_pos s.zp).trans_le bd) s.dp.le
  have bh : un b ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast (of_decide_eq_true g.1).2.2)
  rcases g.2 with w|w
  · have k : (b:ℝ) ≤ 0 ∨ ((p.D:ℝ)+a)*b ≤ M*(M+a) := by
      unfold M;exact_mod_cast of_decide_eq_true w
    rcases k with v|v
    · exact bp.not_ge (div_nonpos_of_nonpos_of_nonneg v mp.le)
    have e : (un p.D+un a)*un b ≤ 1+un a := by unfold un;field_simp;linarith only [v]
    exact s.short.not_ge (Prune.lower_test bh rl e bp bd)
  rw [Bool.and_eq_true] at w
  have h1 := endpoint s.toFit w.1
  have h2 := endpoint s.toFit w.2
  have h0 := Prune.endpoints bh rl rh h1 h2
  unfold Prune.Check at h0
  rw [mul_div_cancel₀ _ s.pos.ne'] at h0
  have ls := mul_le_mul s.ls lo ip s.pos.le
  have ok : (l^2-z^2)*un b ≤ 2*(l*U-z)*(1+z) := by
    linarith only [h0,mul_le_mul_of_nonneg_right ls (add_pos one_pos s.zp).le]
  have pos : 0 < l^2-z^2 := by nlinarith only [s.zp,s.zh,s.height,s.ls]
  have a0 : 0 < l*U-z := by
    have k := pos_of_mul_pos_left ((mul_pos pos bp).trans_le ok) (add_pos one_pos s.zp).le
    linarith only [k]
  linarith only [ok,mul_le_mul_of_nonneg_left bd a0.le,mul_lt_mul_of_pos_right s.failed bp]

#print axioms finish
end Piercing.Cells


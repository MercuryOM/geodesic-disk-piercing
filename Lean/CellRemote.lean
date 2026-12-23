import CellLines
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}

theorem remote_done (s : Fit t p R C S h l c f) (g : Lines t p)
    (b : remote t p = true) (bad : Far R l c (un t.b) (un p.P)) : False := by
  rw [remote,Bool.or_eq_true] at b
  rcases b with v|v
  · exact (bad.2 _ (s.tested v)).not_ge s.ra
  obtain ⟨q,z,U,m⟩ := bad.1
  have r := restrict s g m
  have hp := positive
  have e : (p.S:ℝ)*M ≤ 2*(t.a:ℝ)*p.a ∧ M^2 ≤ (p.s:ℝ)*p.b ∨
    0 < (p.T:ℝ) ∧ (p.S:ℝ)*p.T ≤ 2*(t.a:ℝ)*((p.s:ℝ)-p.T) := by
    unfold M;exact_mod_cast of_decide_eq_true v
  have rp := zero_lt_one.trans_le (s.lower.trans s.ra)
  
  apply m.1.far
  rcases e with ⟨v,w⟩|⟨v,w⟩
  · have a : un p.S ≤ 2*un t.a*un p.a := by unfold un;field_simp;linarith only [v]
    have b : 1 ≤ un p.s*un p.b := by unfold un;field_simp;linarith only [w]
    have pos := nonneg_of_mul_nonneg_right
      ((s.pos.le.trans s.lS).trans a) (by linarith only [s.lower])
    have aa : l ≤ 2*R*un p.a := by
      linarith only [s.lS,a,mul_le_mul_of_nonneg_right s.ra pos]
    have bb : 1 ≤ l*un p.b := by linarith only [b,mul_le_mul_of_nonneg_right s.ls g.bp]
    linarith only [mul_le_mul_of_nonneg_right aa s.pos.le,
      mul_le_mul_of_nonneg_left bb (mul_pos rp m.1.pos).le,
      mul_le_mul_of_nonneg_left r.line (mul_pos rp s.pos).le]
  have tp : 0 < un p.T := div_pos v hp
  have a : un p.S*un p.T ≤ 2*un t.a*(un p.s-un p.T) := by
    unfold un;field_simp;linarith only [w]
  have st := (g.cap tp).1
  have aa : l*un p.T ≤ 2*R*(un p.s-un p.T) := by
    linarith only [a,mul_le_mul_of_nonneg_right s.ra (sub_nonneg.mpr st),
      mul_le_mul_of_nonneg_right s.lS tp.le]
  apply le_of_mul_le_mul_right _ tp
  linarith only [mul_le_mul_of_nonneg_right aa s.pos.le,
    mul_le_mul_of_nonneg_left (st.trans s.ls) (mul_pos rp m.1.pos).le,
    mul_le_mul_of_nonneg_left (r.cap tp) (mul_pos rp s.pos).le]

structure Local (t : Tile) (p : Row) (R C S h l c f d z U V X Y : ℝ) : Prop
    extends Fit t p R C S h l c f where
  limits : Restrictions p U z
  zp : 0 < z
  zh : z ≤ 1
  dp : 0 < d
  topD : d ≤ R
  ratio : 1+z ≤ d*(1-h)
  abs : 1+z ≤ d*(1-|X|)
  upos : 0 ≤ U
  vp0 : 0 ≤ V
  circle : U^2+V^2 = 1
  xx : X = c*U-f*V
  yy : Y = f*U+c*V
  tight : R*S ≤ d*Y → R^2-(R*C-1-z)^2 ≤ 2*d*(R*C-1-z+R*(X*C+Y*S))
  short : d < un p.D+z
  failed : 2*d*(l*U-z) < l^2-z^2

theorem local_case (s : Fit t p R C S h l c f) (g : Lines t p)
    (b : (decide (t.b ≤ p.D) || test t p p.D) = true)
    (bad : Near R C S h l c f (un t.b) (un p.P)) :
    ∃ d z U V X Y, Local t p R C S h l c f d z U V X Y := by
  obtain ⟨q,d,z,U,V,X,Y,k,L,m,zh,dr,rate,ab,vp,eq,x,y,path,fail⟩ := bad
  have r := restrict s g m
  refine ⟨d,z,U,V,X,Y,s,r,m.1.pos,zh,m.1.pos.trans_le m.1.le,dr,rate,ab,
    g.low.trans r.lo,vp,eq,x,y,path.steep,?_,m.1.failed⟩
  rw [Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|b
  · have le : un t.b ≤ un p.D := div_le_div_of_nonneg_right (Int.cast_le.mpr b) positive.le
    linarith only [dr,s.rb,le,m.1.pos]
  linarith only [fail _ (s.tested b)]

#print axioms remote_done
#print axioms local_case
end Piercing.Cells



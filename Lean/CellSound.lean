import CellMesh
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}

theorem edge (s : Params t R C S h l c f)
    (e : t.b*(scale+3*t.U) ≤ 4*scale^2 ∨ 9*scale^2 ≤ 5*t.a*(scale-t.U)) : False := by
  have mp := positive
  have ar : un t.a ≤ R := (div_le_iff₀ mp).mpr (by rw [mul_comm];exact s.fits.a)
  have br : R ≤ un t.b := (le_div_iff₀ mp).mpr (by rw [mul_comm];exact s.fits.b)
  have cu : C ≤ un t.U := (le_div_iff₀ mp).mpr (by rw [mul_comm];exact s.fits.u)
  have rp : 0 ≤ R := by linarith only [s.lo]
  have a : (t.b:ℝ)*(M+3*t.U) ≤ 4*M^2 ∨ 9*M^2 ≤ 5*(t.a:ℝ)*(M-t.U) := by
    unfold M;exact_mod_cast e
  rcases a with a|a
  · have z : un t.b*(1+3*un t.U) ≤ 4 := by unfold un;field_simp;linarith only [a]
    exact s.start.not_ge ((mul_le_mul br (by linarith only [cu])
      (by linarith only [s.cp]) (rp.trans br)).trans z)
  have w : 9 ≤ 5*un t.a*(1-un t.U) := by unfold un;field_simp;linarith only [a]
  have c1 : C ≤ 1 := by nlinarith only [s.unit,sq_nonneg S]
  have ap : 0 < un t.a := by unfold un;exact div_pos s.fits.pos mp
  linarith only [w,s.cap,mul_le_mul_of_nonneg_left (sub_le_sub_left cu 1) ap.le,
    mul_le_mul_of_nonneg_right ar (sub_nonneg.mpr c1)]

theorem row {m : Mesh} (g : proveRow t p m = true) : Right.Closed t := by
  intro R C S h l c f s bad
  rw [proveRow,Bool.or_eq_true,decide_eq_true_eq] at g
  rcases g with e|g
  · exact edge s e
  rw [Bool.and_eq_true,Bool.or_eq_true] at g
  have r := fit (base g.1) s
  have a := bad _ _ r.rb r.proj
  rcases g.2 with d|d
  · exact direct_done r d a
  rw [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at d
  have v := decode d.1
  rcases d.2 with b|b
  · have pos : 1 < un p.start := (one_lt_div positive).mpr (by exact_mod_cast b)
    have block {q d z U : ℝ} (w : Prune.Angular 1 l c (un t.b) (un p.P) q d z U) : False :=
      let y := restrict r v w
      pos.not_ge (y.lo.trans y.hi)
    rcases a with ⟨_,_,_,_,_,_,_,_,_,w,_⟩|⟨⟨_,_,_,w⟩,_⟩
    · exact block w
    exact block w
  rw [Bool.and_eq_true,Bool.and_eq_true] at b
  rcases a with a|a
  · obtain ⟨_,_,_,_,_,_,L⟩ := local_case r v b.1.2 a
    exact mesh L b.2 L.limits.lo (by rw [show un scale = 1 from div_self positive.ne'];exact L.limits.hi)
      (by rw [un,Int.cast_zero,zero_div];exact L.zp.le)
      (by rw [show un scale = 1 from div_self positive.ne'];exact L.zh)
  exact remote_done r v b.1.1 a

theorem sound {tr : Tree} {b : Book} (g : stamp tr b = true) (h : tr.Has t) : Right.Closed t := by
  induction tr generalizing b with
  | leaf a =>
    change a = t at h
    subst a
    cases b with
    | fork => simp [stamp] at g
    | item => exact row g
  | rad _ a b' l r | cos _ a b' l r =>
    cases b with
    | item => simp [stamp] at g
    | fork x y =>
      rw [stamp,Bool.and_eq_true] at g
      rcases h with a|a
      · exact l g.1 a
      exact r g.2 a

#print axioms row
#print axioms sound
end Piercing.Cells


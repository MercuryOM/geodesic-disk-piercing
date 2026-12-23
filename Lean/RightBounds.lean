import RightChart
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}

def Tight (t : Strip.Tile) : Bool :=
  let M := Strip.scale
  decide (t.b*(M+3*t.U) ≤ 4*M^2 ∨ 9*M^2 ≤ 5*t.a*(M-t.U) ∨
    t.x ≤ M ∧ t.x*t.u < t.y*t.L)

def every (p : Strip.Tile → Bool) : Strip.Tree → Bool
  | .leaf x => p x
  | .rad _ a b | .cos _ a b => every p a && every p b

theorem of_every {p : Strip.Tile → Bool} {t : Strip.Tile} {tr : Strip.Tree}
    (g : every p tr = true) (h : tr.Has t) : p t = true := by
  induction tr with
  | leaf a =>
    change a = t at h
    subst a;exact g
  | rad _ a b l r | cos _ a b l r =>
    rw [every,Bool.and_eq_true] at g
    exact Or.elim h (l g.1) (r g.2)

open Strip (un Fits)
theorem bounds {t : Strip.Tile} (g : Tight t = true) (ok : t.ok = true)
    (f : Fits t R C h) (rp : 0 < R) (cp : 0 ≤ C) (_sp : 0 ≤ S) (unit : C^2+S^2 = 1)
    (a : 4 < R*(1+3*C)) (b : R*(1-C) < 1.8) :
    un t.x ≤ 1 ∧ un t.x*S < un t.y*C := by
  have mul := Strip.positive
  have ar : un t.a ≤ R := (div_le_iff₀ mul).mpr (by rw [mul_comm];exact f.a)
  have br : R ≤ un t.b := (le_div_iff₀ mul).mpr (by rw [mul_comm];exact f.b)
  have cl : un t.L ≤ C := (div_le_iff₀ mul).mpr (by rw [mul_comm];exact f.l)
  have cu : C ≤ un t.U := (le_div_iff₀ mul).mpr (by rw [mul_comm];exact f.u)
  have ap := show 0 < un t.a from div_pos f.pos mul
  have n1 : ¬ un t.b*(1+3*un t.U) ≤ 4 := fun w =>
    a.not_ge ((mul_le_mul br (by linarith) (by linarith) (rp.le.trans br)).trans w)
  have n2 : ¬ 9 ≤ 5*un t.a*(1-un t.U) := by
    intro w
    have c1 : C ≤ 1 := by nlinarith only [unit,sq_nonneg S]
    have m := mul_le_mul_of_nonneg_left (sub_le_sub_left cu 1) ap.le
    linarith only [w,m,b,mul_le_mul_of_nonneg_right ar (sub_nonneg.mpr c1)]
  obtain ⟨lp,_,_,up,_,uc,hx,hy,_⟩ := ((Strip.rect ok).resolve_left n1).resolve_left n2
  have su : S ≤ un t.u := by
    apply le_of_sq_le_sq _ up
    linarith only [uc,unit,pow_le_pow_left₀ lp.le cl 2]
  have e : (t.b:ℝ)*(Strip.M+3*t.U) ≤ 4*Strip.M^2 ∨
      9*Strip.M^2 ≤ 5*(t.a:ℝ)*(Strip.M-t.U) ∨
      (t.x:ℝ) ≤ Strip.M ∧ (t.x:ℝ)*t.u < (t.y:ℝ)*t.L := by
    unfold Tight at g
    unfold Strip.M
    exact_mod_cast of_decide_eq_true g
  rcases e with w|w|⟨w,k⟩
  · exfalso;apply n1;unfold un;field_simp;linarith only [w]
  · exfalso;apply n2;unfold un;field_simp;linarith only [w]
  have g : un t.x * un t.u < un t.y * un t.L := by unfold un;field_simp;linarith only [k]
  exact ⟨(div_le_one mul).mpr w,lt_of_le_of_lt (mul_le_mul_of_nonneg_left su hx)
    (g.trans_le (mul_le_mul_of_nonneg_left cl hy.le))⟩

#print axioms bounds
end Piercing.Right


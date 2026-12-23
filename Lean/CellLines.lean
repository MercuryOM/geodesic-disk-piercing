import CellTest
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}

structure Lines (t : Tile) (p : Row) : Prop where
  bp : 0 ≤ un p.b
  eq : un p.a = un p.b-un p.c
  slope : un p.b*(un p.S-1) ≤ 1-un p.c
  cap : 0 < un p.T → un p.T ≤ un p.s ∧ un p.T ≤ un p.P ∧
    (un p.S-1+un t.b)^2-un t.b^2 ≤ 2*un p.T*(un p.S-1+un t.b-un p.P)
  low : 0 ≤ un p.start
  start : un p.start ≤ un p.a ∨ (0 < un p.T ∧ un p.start*un p.T ≤ un p.s-un p.T)

theorem decode (g : lines t p = true) : Lines t p := by
  have e : 0 ≤ (p.b:ℝ) ∧ (p.a:ℝ) = (p.b:ℝ)-p.c ∧ (p.b:ℝ)*((p.S:ℝ)-M) ≤ M*(M-p.c) ∧
    ((p.T:ℝ) = 0 ∨ (0 < (p.T:ℝ) ∧ (p.T:ℝ) ≤ p.s ∧ (p.T:ℝ) ≤ p.P ∧
      ((p.S:ℝ)-M+t.b)^2-(t.b:ℝ)^2 ≤ 2*(p.T:ℝ)*((p.S:ℝ)-M+t.b-p.P))) ∧
    0 ≤ (p.start:ℝ) ∧ ((p.start:ℝ) ≤ p.a ∨ (0 < (p.T:ℝ) ∧
      (p.start:ℝ)*p.T ≤ M*((p.s:ℝ)-p.T))) := by
    unfold lines at g;unfold M;exact_mod_cast of_decide_eq_true g
  obtain ⟨a,b,c,r,u,s⟩ := e
  have mp := positive
  constructor <;> unfold un
  · positivity
  · rw [b,sub_div]
  · field_simp;linarith only [c]
  · intro tp
    rcases r with v|⟨_,x,y,z⟩
    · rw [v,zero_div] at tp;exact (lt_irrefl _ tp).elim
    refine ⟨div_le_div_of_nonneg_right x mp.le,div_le_div_of_nonneg_right y mp.le,?_⟩
    field_simp;linarith only [z]
  · positivity
  rcases s with h|⟨a,b⟩
  · exact .inl (div_le_div_of_nonneg_right h mp.le)
  right;refine ⟨by positivity,?_⟩
  field_simp;linarith only [b]

structure Restrictions (p : Row) (U z : ℝ) : Prop where
  lo : un p.start ≤ U
  hi : U ≤ 1
  line : un p.a+un p.b*z ≤ U
  cap : 0 < un p.T → z+un p.s-un p.T ≤ un p.T*U

theorem restrict {q : ℝ} (s : Fit t p R C S h l c f) (g : Lines t p)
    (m : Prune.Angular 1 l c (un t.b) (un p.P) q d z U) : Restrictions p U z := by
  have a := m.1
  have cl := s.c1.trans s.ch
  have lp := s.height.trans_le s.ls
  have basic := (a.basic m.2.1 cl one_pos).1
  have uc : 0 ≤ U+c := nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr cl) (add_pos one_pos a.pos).le).trans basic) (sub_pos.mpr lp)
  have ln : un p.a+un p.b*z ≤ U := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (lp.trans_le s.lS))
    rw [g.eq]
    linarith only [basic,mul_le_mul_of_nonneg_right g.slope (add_pos one_pos a.pos).le,
      mul_le_mul_of_nonneg_right s.lS uc,mul_le_mul_of_nonneg_right s.c1 (add_pos one_pos a.pos).le,
      mul_le_mul_of_nonneg_left s.c1 (sub_pos.mpr (lp.trans_le s.lS)).le]
  have cap (tp : 0 < un p.T) : z+un p.s-un p.T ≤ un p.T*U := by
    obtain ⟨ts,tu,bd⟩ := g.cap tp
    have hh : Prune.Cap l 1 (un t.b) (un p.P) (un p.S) (un p.T) :=
      ⟨s.lS,by linarith only [s.ph,lp,s.lS],bd⟩
    have e : 0 ≤ un t.b^2+q^2-2*q*un p.P := by
      linarith only [sq_nonneg (q-un p.P),pow_le_pow_left₀ s.pp s.ph 2]
    have line := (Prune.angular hh m.2.2 (Real.sqrt_nonneg _) (Real.sq_sqrt e)
      (ts.trans s.ls) a.pos).2.1 tu a.tp
    linarith only [s.ls,line]
  refine ⟨?_,(abs_le.mp a.unit).2,ln,cap⟩
  rcases g.start with w|⟨tp,w⟩
  · linarith only [w,ln,mul_nonneg g.bp a.pos.le]
  apply le_of_mul_le_mul_left _ tp
  linarith only [w,cap tp,a.pos]

#print axioms restrict
end Piercing.Cells

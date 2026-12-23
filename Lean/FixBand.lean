import FixBox
namespace Piercing.Fix
open Grid (base base_pos)
structure Band where
  short : Bool
  K : ℤ
  T : ℤ
  L : ℤ
  C : ℤ
  t : ℤ
  B : ℤ
  start : ℤ

def Band.valid (g : Band) (r : Row) : Bool := decide
  (r.K = g.K ∧ r.T = g.T ∧ r.L = g.L ∧ r.c = g.C ∧ r.t = g.t ∧ r.rad = g.B ∧
    0 ≤ r.K ∧ 0 ≤ r.F ∧ 0 < r.A ∧ 0 ≤ r.L ∧ r.L ≤ base ∧ 0 ≤ r.S ∧
    r.S^2+r.T^2 ≤ base^2 ∧ r.V^2+r.G^2 ≤ base^2 ∧ 0 ≤ r.W ∧ base^2 ≤ r.W^2+r.F^2 ∧
    ((g.short = true ∧ 56*base^2 ≤ r.A*(34*r.F-6*base)) ∨
     (g.short = false ∧ base^3 ≤ r.A*(2*r.K*r.F))))

def Range (g : Band) (l h : ℤ) := ∀ U : ℝ, l ≤ U → U ≤ h →
  ∃ r, Verified r ∧ g.valid r = true ∧ r.F ≤ U ∧ U ≤ r.G

variable {g : Band} {r : Row} {l h j : ℤ}

theorem single (v : Verified r) (e : g.valid r = true) : Range g r.F r.G :=
  fun _ a b => ⟨r,v,e,a,b⟩
theorem join (a : Range g l h) (b : Range g h j) : Range g l j := by
  intro U lo hi
  rcases le_total U (h:ℝ) with u|u
  · exact a U lo u
  exact b U u hi

structure FitsBand (g : Band) (k c t b U L : ℝ) : Prop where
  kp : 0 ≤ k
  lo : g.K ≤ M*k
  hi : M*k ≤ g.T
  c0 : 0 ≤ c
  c1 : M*c = g.C
  t0 : 0 ≤ t
  tl : g.t ≤ M*t
  th : M*t ≤ (g.t:ℝ)+1
  rb : g.B ≤ M*b
  low : (g.L:ℝ) ≤ L
  left : (g.start:ℝ) ≤ U

noncomputable def Gain (short : Bool) (k u : ℝ) := if short then (34*u-6)/56 else 2*k*u

set_option maxHeartbeats 1200000 in
theorem choose_row {k c t b u L V : ℝ}
    (h : FitsBand g k c t b (M*u) L) (rows : Range g g.start base)
    (circle : (M*u)^2 + V^2 = M^2) (hv : 0 ≤ V) :
    ∃ r, Verified r ∧ Config r k c t b (M*u) V ∧ (r.L:ℝ) ≤ L ∧ M ≤ r.A * Gain g.short k u := by
  have hu : M*u ≤ M := by nlinarith only [circle,base_pos,sq_nonneg V]
  obtain ⟨r,v,e,a,b'⟩ := rows _ h.left hu
  unfold Band.valid at e
  obtain ⟨k0,k1,l0,c0,t0,b0,z⟩ := of_decide_eq_true e
  have kr : r.K ≤ M*k := k0 ▸ h.lo
  have tr : M*k ≤ r.T := k1 ▸ h.hi
  have H : 0 ≤ (r.K:ℝ) ∧ 0 ≤ (r.F:ℝ) ∧ 0 < (r.A:ℝ) ∧ 0 ≤ (r.L:ℝ) ∧
      (r.L:ℝ) ≤ M ∧ 0 ≤ (r.S:ℝ) ∧ (r.S:ℝ)^2+(r.T:ℝ)^2 ≤ M^2 ∧
      (r.V:ℝ)^2+(r.G:ℝ)^2 ≤ M^2 ∧ 0 ≤ (r.W:ℝ) ∧ M^2 ≤ (r.W:ℝ)^2+(r.F:ℝ)^2 ∧
      ((g.short = true ∧ 56*M^2 ≤ (r.A:ℝ)*(34*r.F-6*M)) ∨
      (g.short = false ∧ M^3 ≤ (r.A:ℝ)*(2*r.K*r.F))) := by
    unfold M
    exact_mod_cast z
  obtain ⟨rk,rf,ra,rl,ll,rs,st,vg,rw,wf,ha⟩ := H
  have up := rf.trans a
  have mp := mul_nonneg base_pos.le h.kp
  refine ⟨r,v,⟨h.kp,kr,tr,rs,?_,up,a,b',hv,?_,?_,ra,rl,ll,h.c0,by rw [c0,h.c1],
    h.t0,by rw [t0];exact h.tl,by rw [t0];exact h.th,by rw [b0];exact h.rb⟩,
    by rw [l0];exact h.low,?_⟩
  · have hh := pow_le_pow_left₀ mp tr 2
    have hk : 0 ≤ 1-k^2 := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos base_pos)
      linarith only [st,hh,sq_nonneg (r.S:ℝ)]
    apply le_of_sq_le_sq _ (mul_nonneg base_pos.le (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt hk]
    linarith only [st,hh]
  · apply le_of_sq_le_sq _ hv
    linarith only [circle,vg,pow_le_pow_left₀ up b' 2]
  · apply le_of_sq_le_sq _ rw
    linarith only [circle,wf,pow_le_pow_left₀ rf a 2]
  rcases ha with ⟨e,ha⟩|⟨e,ha⟩
  · simp only [Gain,e,ite_true]
    apply le_of_mul_le_mul_left _ base_pos
    linarith only [ha,mul_le_mul_of_nonneg_left a ra.le]
  simp only [Gain,e,Bool.false_eq_true,ite_false]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos base_pos)
  linarith only [ha,mul_le_mul_of_nonneg_left (mul_le_mul kr a rf mp) ra.le]

#print axioms choose_row
end Piercing.Fix


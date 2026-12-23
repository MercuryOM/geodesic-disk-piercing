import CellRule
import RightEnd
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}

noncomputable abbrev M : ℝ := (scale:ℝ)
structure Base (p : Row) (t : Tile) : Prop where
  lower : 1 ≤ un t.a
  upper : un t.a ≤ un t.b
  l0 : 0 ≤ un t.L
  u0 : un t.U ≤ 1
  sin0 : 0 ≤ un t.u
  sin2 : 1 ≤ un t.L^2+un t.u^2
  x0 : 0 ≤ un t.x
  y0 : 0 < un t.y
  h0 : 0 ≤ un t.h
  height : 1 < un p.s
  ss : un p.s ≤ un p.S
  sl : un p.s^2 ≤ un t.x^2+un t.y^2
  su : un t.x^2+un t.y^2 ≤ un p.S^2
  up : 0 ≤ un p.u
  ul : un p.u*un p.S ≤ un t.x
  uh : un t.x ≤ un p.c*un p.s
  ch : un p.c ≤ 1
  vp : 0 ≤ un p.v
  vl : un p.v*un p.S ≤ un t.y
  vh : un t.y ≤ un p.f*un p.s
  pp : 0 ≤ un p.P
  ph : un p.P ≤ un t.b
  top : un p.P = un t.b ∨ un t.b*(un p.c*un t.U+un p.f*un t.u) ≤ un p.P

set_option maxHeartbeats 2000000 in
theorem base (g : baseOK t p = true) : Base p t := by
  have e : M ≤ (t.a:ℝ) ∧ (t.a:ℝ) ≤ t.b ∧ 0 ≤ (t.L:ℝ) ∧ (t.U:ℝ) ≤ M ∧ 0 ≤ (t.u:ℝ) ∧
    M^2 ≤ (t.L:ℝ)^2+(t.u:ℝ)^2 ∧ 0 ≤ (t.x:ℝ) ∧ 0 < (t.y:ℝ) ∧ 0 ≤ (t.h:ℝ) ∧
    M < (p.s:ℝ) ∧ (p.s:ℝ) ≤ p.S ∧ (p.s:ℝ)^2 ≤ (t.x:ℝ)^2+(t.y:ℝ)^2 ∧
    (t.x:ℝ)^2+(t.y:ℝ)^2 ≤ (p.S:ℝ)^2 ∧ 0 ≤ (p.u:ℝ) ∧ (p.u:ℝ)*p.S ≤ M*t.x ∧
    M*t.x ≤ (p.c:ℝ)*p.s ∧ (p.c:ℝ) ≤ M ∧ 0 ≤ (p.v:ℝ) ∧ (p.v:ℝ)*p.S ≤ M*t.y ∧
    M*t.y ≤ (p.f:ℝ)*p.s ∧ 0 ≤ (p.P:ℝ) ∧ (p.P:ℝ) ≤ t.b ∧
    ((p.P:ℝ) = t.b ∨ (t.b:ℝ)*((p.c:ℝ)*t.U+(p.f:ℝ)*t.u) ≤ M^2*p.P) := by
    unfold baseOK at g;unfold M;exact_mod_cast of_decide_eq_true g
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,q,r,s,u,v,w,x,y⟩ := e
  have mp := positive
  constructor <;> unfold un
  · exact (one_le_div mp).mpr a
  · exact div_le_div_of_nonneg_right b mp.le
  · positivity
  · exact (div_le_one mp).mpr d
  · positivity
  · field_simp;linarith only [f]
  · positivity
  · positivity
  · positivity
  · exact (one_lt_div mp).mpr j
  · exact div_le_div_of_nonneg_right k mp.le
  · field_simp;linarith only [l]
  · field_simp;linarith only [m]
  · positivity
  · field_simp;linarith only [o]
  · field_simp;linarith only [q]
  · exact (div_le_one mp).mpr r
  · positivity
  · field_simp;linarith only [u]
  · field_simp;linarith only [v]
  · positivity
  · exact div_le_div_of_nonneg_right x mp.le
  rcases y with z|z
  · left;rw [z]
  right;field_simp;linarith only [z]

structure Fit (t : Tile) (p : Row) (R C S h l c f : ℝ) : Prop extends Params t R C S h l c f, Base p t where
  ra : un t.a ≤ R
  rb : R ≤ un t.b
  cl : un t.L ≤ C
  cu : C ≤ un t.U
  sb : S ≤ un t.u
  hl : un t.h ≤ h
  ls : un p.s ≤ l
  lS : l ≤ un p.S
  c0 : un p.u ≤ c
  c1 : c ≤ un p.c
  f0 : un p.v ≤ f
  f1 : f ≤ un p.f
  proj : un t.b*(c*C+f*S) ≤ un p.P

theorem fit (b : Base p t) (s : Params t R C S h l c f) : Fit t p R C S h l c f := by
  have low {i : ℤ} {a : ℝ} (h : i ≤ M*a) : un i ≤ a := (div_le_iff₀ positive).mpr (by rwa [mul_comm])
  have hi {i : ℤ} {a : ℝ} (h : M*a ≤ i) : a ≤ un i := (le_div_iff₀ positive).mpr (by rwa [mul_comm])
  have cl := low s.fits.l
  have cu := hi s.fits.u
  have sb : S ≤ un t.u := by
    apply le_of_sq_le_sq _ b.sin0
    linarith only [s.unit,b.sin2,pow_le_pow_left₀ b.l0 cl 2]
  have eq : l^2 = un t.x^2+un t.y^2 := by
    rw [← s.x,← s.y];linear_combination -l^2*s.dir
  have ls := le_of_sq_le_sq (b.sl.trans_eq eq.symm) s.pos.le
  have lS := le_of_sq_le_sq (eq.trans_le b.su) ((zero_lt_one.trans b.height).le.trans b.ss)
  have c1 : c ≤ un p.c := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans b.height)
    linarith only [s.x,b.uh,mul_le_mul_of_nonneg_right ls s.east]
  have f1 : f ≤ un p.f := by
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans b.height)
    linarith only [s.y,b.vh,mul_le_mul_of_nonneg_right ls s.north.le]
  refine ⟨s,b,low s.fits.a,hi s.fits.b,cl,cu,sb,low s.fits.ratio,ls,lS,?_,c1,?_,f1,?_⟩
  · apply le_of_mul_le_mul_left _ s.pos
    linarith only [s.x,b.ul,mul_le_mul_of_nonneg_left lS b.up]
  · apply le_of_mul_le_mul_left _ s.pos
    linarith only [s.y,b.vl,mul_le_mul_of_nonneg_left lS b.vp]
  have rp := zero_le_one.trans (b.lower.trans b.upper)
  rcases b.top with e|e
  · rw [e];exact mul_le_of_le_one_right rp (Right.scalar s.dir s.unit)
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul c1 cu s.cp.le (s.east.trans c1))
    (mul_le_mul f1 sb s.sp (s.north.le.trans f1))) rp) e

#print axioms fit
end Piercing.Cells


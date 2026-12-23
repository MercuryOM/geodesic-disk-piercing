import FixCuts
namespace Piercing.Fix
open Grid (base base_pos)

structure Config (r : Row) (k c t b U V : ℝ) : Prop where
  kpos : 0 ≤ k
  k0 : r.K ≤ M*k
  k1 : M*k ≤ r.T
  y0 : 0 ≤ (r.S:ℝ)
  y1 : r.S ≤ M*Real.sqrt (1-k^2)
  u0 : 0 ≤ U
  ul : r.F ≤ U
  uh : U ≤ r.G
  v0 : 0 ≤ V
  vl : r.V ≤ V
  vh : V ≤ r.W
  hp : 0 < (r.A:ℝ)
  l0 : 0 ≤ (r.L:ℝ)
  l1 : (r.L:ℝ) ≤ M
  c0 : 0 ≤ c
  c1 : M*c = r.c
  t0 : 0 ≤ t
  tl : r.t ≤ M*t
  th : M*t ≤ (r.t:ℝ)+1
  rb : r.rad ≤ M*b

structure Spec (r : Row) (k c t b U V X Y D d R : ℝ) : Prop extends Config r k c t b U V where
  hd : 0 ≤ d
  hr : M ≤ R
  dir : X^2+Y^2 = M^2
  dot : X*U+Y*V = M*D
  top : D ≤ M
  first : d-M ≤ R
  low : min (M*d) ((r.L:ℝ)*d+M^2) ≤ M*R
  support : M^2+(Real.sqrt (1-k^2)*|Y|+k*X)*d ≤ M*R
  virt : M^2*(d^2+(r.A:ℝ)^2)-2*M*r.A*d*D ≤ (M*R+M*r.A)^2
  extra : M*(d-R) ≤ (r.A:ℝ)*(M+D)

structure Window (a : Box) (pos : Bool) (x : ℤ) (X Y D : ℝ) : Prop where
  xl : (x:ℝ) ≤ X
  xh : X ≤ a.w
  yl : (a.lo pos:ℝ) ≤ Y
  yh : Y ≤ a.hi pos
  top : D ≤ a.D

def Reach (k c t b X Y B : ℝ) : Prop :=
  M ≤ B ∧ -(B*(k*X)) ≤ M^2 ∧ B*(t*X+c*|Y|) ≤ b*M^2

variable {r : Row} {a : Box} {pos : Bool} {x : ℤ} {k c t b U V X Y D d R : ℝ}

theorem prod_max {w y l h : ℝ} (hw : X ≤ w) (hy : 0 ≤ y) (hl : l ≤ y) (hh : y ≤ h) :
    X*y ≤ max (w*l) (w*h) := by
  apply le_trans (mul_le_mul_of_nonneg_right hw hy)
  rcases le_total 0 w with g|g
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hh g)
  exact le_max_of_le_left (mul_le_mul_of_nonpos_left hl g)

theorem prod_min {w y l h : ℝ} (hw : w ≤ X) (hy : 0 ≤ y) (hl : l ≤ y) (hh : y ≤ h) :
    min (w*l) (w*h) ≤ X*y := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hw hy)
  rcases le_total 0 w with g|g
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left hl g)
  exact min_le_of_right_le (mul_le_mul_of_nonpos_left hh g)

set_option maxHeartbeats 1600000 in
theorem bounds (s : Spec r k c t b U V X Y D d R) (h : a.valid r pos x = true)
    (hx : (x:ℝ) ≤ X) (hw : X ≤ a.w) (sg : if pos then 0 ≤ Y else Y ≤ 0) :
    Window a pos x X Y D ∧ Bounds r a d R ∧ Reach k c t b X Y a.B := by
  have e : (x:ℝ) ≤ a.w ∧ 0 ≤ (a.y:ℝ) ∧ 0 ≤ (a.Y:ℝ) ∧
      (a.y:ℝ)^2+(x:ℝ)^2 ≤ M^2 ∧ (a.y:ℝ)^2+(a.w:ℝ)^2 ≤ M^2 ∧
      (M^2 ≤ (a.Y:ℝ)^2 ∨ (0 ≤ (x:ℝ) ∧ M^2 ≤ (a.Y:ℝ)^2+(x:ℝ)^2) ∨
        ((a.w:ℝ) ≤ 0 ∧ M^2 ≤ (a.Y:ℝ)^2+(a.w:ℝ)^2)) ∧
      (M ≤ (a.D:ℝ) ∨ max ((a.w:ℝ)*r.F) ((a.w:ℝ)*r.G) +
        max ((a.hi pos:ℝ)*r.V) ((a.hi pos:ℝ)*r.W) ≤ M*a.D) ∧
      0 ≤ (a.J:ℝ) ∧ (a.J:ℝ) ≤ M ∧ ((a.J:ℝ) = 0 ∨
        M*a.J ≤ (r.S:ℝ)*a.y+min ((x:ℝ)*r.K) ((x:ℝ)*r.T)) ∧
      (a.Z:ℝ)^2+(a.D:ℝ)^2 ≤ M^2 ∧ M ≤ (a.B:ℝ) ∧
      -((a.B:ℝ)*min ((x:ℝ)*r.K) ((x:ℝ)*r.T)) ≤ M^3 ∧
      (a.B:ℝ)*(max ((a.w:ℝ)*r.t) ((a.w:ℝ)*((r.t:ℝ)+1))+(r.c:ℝ)*a.Y) ≤ (r.rad:ℝ)*M^2 := by
    unfold Box.valid at h
    exact_mod_cast of_decide_eq_true h
  obtain ⟨_,ay,yz,el,er,ey,ed,j0,j1,ej,ez,bm,back,front⟩ := e
  have ym : (a.y:ℝ) ≤ |Y| := by
    rw [le_abs]
    rcases le_total 0 X with g|g
    · by_contra! h0
      nlinarith only [er,s.dir,h0,g,hw]
    by_contra! h0
    nlinarith only [el,s.dir,h0,g,hx]
  have yp : |Y| ≤ (a.Y:ℝ) := by
    apply le_of_sq_le_sq _ yz
    rw [sq_abs]
    rcases ey with e|⟨g,e⟩|⟨g,e⟩
    · linarith only [e,s.dir,sq_nonneg X]
    · linarith only [e,s.dir,pow_le_pow_left₀ g hx 2]
    nlinarith only [e,s.dir,g,hw]
  have ys : (a.lo pos:ℝ) ≤ Y ∧ Y ≤ a.hi pos := by
    cases pos <;> simp [Box.lo,Box.hi] at sg ⊢
    · rw [abs_of_nonpos sg] at ym yp
      constructor <;> linarith
    rw [abs_of_nonneg sg] at ym yp
    exact ⟨ym,yp⟩
  have dt : D ≤ a.D := by
    rcases ed with g|g
    · exact s.top.trans g
    apply le_of_mul_le_mul_left _ base_pos
    rw [← s.dot]
    exact (add_le_add (prod_max hw s.u0 s.ul s.uh) (prod_max ys.2 s.v0 s.vl s.vh)).trans g
  have km := prod_min hx (mul_nonneg base_pos.le s.kpos) s.k0 s.k1
  have bp := base_pos.le.trans bm
  refine ⟨⟨hx,hw,ys.1,ys.2,dt⟩,⟨?_,pow_le_pow_left₀ j0 j1 2,?_,s.low,
    pow_le_pow_left₀ s.l0 s.l1 2,?_,?_⟩,bm,?_,?_⟩
  · rcases ej with h0|h0
    · rw [h0,zero_mul,zero_add,sq];exact mul_le_mul_of_nonneg_left s.hr base_pos.le
    have le : (a.J:ℝ) ≤ Real.sqrt (1-k^2)*|Y|+k*X := by
      apply le_of_mul_le_mul_left _ base_pos
      linarith only [h0,km,mul_le_mul s.y1 ym ay
        (s.y0.trans s.y1)]
    linarith only [s.support,mul_le_mul_of_nonneg_right le s.hd]
  · linarith only [mul_le_mul_of_nonneg_left s.first base_pos.le]
  · linarith only [s.virt,mul_le_mul_of_nonneg_left ez (sq_nonneg (r.A:ℝ)),
      mul_le_mul_of_nonneg_left dt (mul_nonneg (mul_nonneg base_pos.le s.hp.le) s.hd)]
  · exact add_nonneg (mul_nonneg base_pos.le (base_pos.le.trans s.hr))
      (mul_nonneg base_pos.le s.hp.le)
  · apply le_of_mul_le_mul_left _ base_pos
    linarith only [back,mul_le_mul_of_nonneg_left km bp]
  apply le_of_mul_le_mul_left _ base_pos
  have tm := prod_max hw (mul_nonneg base_pos.le s.t0) s.tl s.th
  rw [← s.c1] at front
  linarith only [front,mul_le_mul_of_nonneg_left s.rb (sq_nonneg M),
    mul_le_mul_of_nonneg_left tm bp,
    mul_le_mul_of_nonneg_left yp (mul_nonneg bp (mul_nonneg base_pos.le s.c0))]

end Piercing.Fix

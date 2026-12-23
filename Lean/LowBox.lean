import LowCuts
namespace Piercing.Low
open Grid (base base_pos)

structure Spec (r : Row) (X Y d R : ℝ) : Prop where
  hp : 0 < (r.A:ℝ)
  l0 : 0 ≤ (r.L:ℝ)
  l1 : (r.L:ℝ) ≤ M
  t0 : 0 ≤ (r.T:ℝ)
  h0 : 0 ≤ (r.H:ℝ)
  hd : 0 ≤ d
  hr : M ≤ R
  dir : X^2+Y^2 = M^2
  first : d-M ≤ R
  low : (r.H:ℝ) ≤ X → min (M*d) ((r.L:ℝ)*d+M^2) ≤ M*R
  support : M^3+((r.T:ℝ)*|Y|-|X| *r.H)*d ≤ M^2*R
  pos : r.strong = true → 0 ≤ X → 0 ≤ Y → M^3+(r.T:ℝ)*|Y| *d ≤ M^2*R
  neg : r.strong = true → X ≤ 0 → Y ≤ 0 →
    M^3+(r.T:ℝ)*|Y| *d ≤ M^2*R ∨ M^2+(0.991*|Y|+0.13*X)*d ≤ M*R
  virt : M^2*(d^2+(r.A:ℝ)^2)-2*M*r.A*d*X ≤ (M*R+M*r.A)^2
  extra : M*(d-R) ≤ (r.A:ℝ)*(M+X)

structure Window (a : Box) (pos : Bool) (x : ℤ) (X Y : ℝ) : Prop where
  xl : (x:ℝ) ≤ X
  xh : X ≤ a.w
  yl : (a.lo pos:ℝ) ≤ Y
  yh : Y ≤ a.hi pos

def Dual (r : Row) (B N X Y : ℝ) : Prop :=
  0 ≤ (r.rad:ℝ)*M+N*Y ∧ M^2*(B^2+N^2)+2*M*B*N*X ≤ ((r.rad:ℝ)*M+N*Y)^2

def Reach (r : Row) (X Y B : ℝ) : Prop :=
  M ≤ B ∧ 4*B ≤ max (15*M) (4*(r.rad:ℝ)) ∧ ∃ N : ℝ, 0 ≤ N ∧
    (Dual r B N X (-(r.H:ℝ)) ∨ (r.strong = false ∧ Dual r B N Y r.W))

variable {r : Row} {a : Box} {pos : Bool} {x : ℤ} {X Y d R : ℝ}

theorem extend_dual {v z : ℤ} (h : dual r a v z) (hv : X ≤ v)
    (hb : M ≤ (a.B:ℝ)) (hn : 0 ≤ (a.N:ℝ)) : Dual r a.B a.N X z := by
  have e : Dual r a.B a.N v z := by unfold Dual M;unfold dual at h;exact_mod_cast h
  exact ⟨e.1,le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hv
    (mul_nonneg (mul_nonneg (by have := base_pos;positivity) (base_pos.le.trans hb)) hn)) _) e.2⟩

set_option maxHeartbeats 1600000 in
theorem bounds (s : Spec r X Y d R) (h : a.valid r pos x = true)
    (hx : (x:ℝ) ≤ X) (hw : X ≤ a.w) (sg : if pos then 0 ≤ Y else Y ≤ 0) :
    Window a pos x X Y ∧ Bounds r a d R ∧ Reach r X Y a.B := by
  have e : (x:ℝ) ≤ a.w ∧ 0 ≤ (a.y:ℝ) ∧ 0 ≤ (a.Y:ℝ) ∧
      (a.y:ℝ)^2+(x:ℝ)^2 ≤ M^2 ∧ (a.y:ℝ)^2+(a.w:ℝ)^2 ≤ M^2 ∧
      (M^2 ≤ (a.Y:ℝ)^2 ∨ (0 ≤ (x:ℝ) ∧ M^2 ≤ (a.Y:ℝ)^2+(x:ℝ)^2) ∨
        ((a.w:ℝ) ≤ 0 ∧ M^2 ≤ (a.Y:ℝ)^2+(a.w:ℝ)^2)) ∧
      ((a.L:ℝ) = 0 ∨ ((r.H:ℝ) ≤ x ∧ (a.L:ℝ) = r.L)) ∧
      0 ≤ (a.J:ℝ) ∧ (a.J:ℝ) ≤ M ∧ ((a.J:ℝ) = 0 ∨
        M*a.J ≤ (r.T:ℝ)*a.y-max (-(x:ℝ)) a.w*r.H ∨
        (r.strong = true ∧ M*a.J ≤ (r.T:ℝ)*a.y ∧
          ((0 ≤ (x:ℝ) ∧ 0 ≤ (a.lo pos:ℝ)) ∨
          ((a.w:ℝ) ≤ 0 ∧ (a.hi pos:ℝ) ≤ 0 ∧ 1000*(a.J:ℝ) ≤ 991*(a.y:ℝ)+130*x)))) ∧
      (a.Z:ℝ)^2+(a.w:ℝ)^2 ≤ M^2 ∧ M ≤ (a.B:ℝ) ∧
      4*(a.B:ℝ) ≤ max (15*M) (4*(r.rad:ℝ)) ∧ 0 ≤ (a.N:ℝ) ∧
      (dual r a a.w (-r.H) ∨ (r.strong = false ∧ dual r a (a.hi pos) r.W)) := by
    unfold M
    unfold Box.valid at h
    exact_mod_cast of_decide_eq_true h
  obtain ⟨_,ay,yz,el,er,ey,ed,j0,j1,ej,ez,bm,cap,hn,dual⟩ := e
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
  have jbase (le : M*(a.J:ℝ) ≤ (r.T:ℝ)*|Y|)
      (ht : M^3+(r.T:ℝ)*|Y| *d ≤ M^2*R) : (a.J:ℝ)*d+M^2 ≤ M*R := by
    apply le_of_mul_le_mul_left _ base_pos
    linarith only [ht,mul_le_mul_of_nonneg_right le s.hd]
  refine ⟨⟨hx,hw,ys.1,ys.2⟩,⟨?_,pow_le_pow_left₀ j0 j1 2,?_,?_,?_,?_,?_⟩,bm,cap,a.N,hn,?_⟩
  · rcases ej with h|h|⟨g,l,p⟩
    · rw [h,zero_mul,zero_add,sq];exact mul_le_mul_of_nonneg_left s.hr base_pos.le
    · have ax : |X| ≤ max (-(x:ℝ)) a.w :=
        abs_le.mpr ⟨by linarith only [le_max_left (-(x:ℝ)) (a.w:ℝ),hx],hw.trans (le_max_right _ _)⟩
      have le := h.trans (sub_le_sub (mul_le_mul_of_nonneg_left ym s.t0)
        (mul_le_mul_of_nonneg_right ax s.h0))
      apply le_of_mul_le_mul_left _ base_pos
      linarith only [s.support,mul_le_mul_of_nonneg_right le s.hd]
    have le := l.trans (mul_le_mul_of_nonneg_left ym s.t0)
    rcases p with ⟨p,q⟩|⟨p,q,c⟩
    · exact jbase le (s.pos g (p.trans hx) (q.trans ys.1))
    rcases s.neg g (hw.trans p) (ys.2.trans q) with m|m
    · exact jbase le m
    have e : (a.J:ℝ) ≤ 0.991*|Y|+0.13*X := by linarith only [c,ym,hx]
    linarith only [m,mul_le_mul_of_nonneg_right e s.hd]
  · linarith only [mul_le_mul_of_nonneg_left s.first base_pos.le]
  · rcases ed with g|⟨g,p⟩
    · apply min_le_of_right_le
      rw [g,zero_mul,zero_add,sq];exact mul_le_mul_of_nonneg_left s.hr base_pos.le
    rw [p];exact s.low (g.trans hx)
  · rcases ed with g|⟨_,g⟩
    · rw [g,zero_pow (by decide)];exact sq_nonneg _
    rw [g];exact pow_le_pow_left₀ s.l0 s.l1 2
  · linarith only [s.virt,mul_le_mul_of_nonneg_left ez (sq_nonneg (r.A:ℝ)),
      mul_le_mul_of_nonneg_left hw (mul_nonneg (mul_nonneg base_pos.le s.hp.le) s.hd)]
  · exact add_nonneg (mul_nonneg base_pos.le (base_pos.le.trans s.hr))
      (mul_nonneg base_pos.le s.hp.le)
  rcases dual with g|⟨g,v⟩
  · left;simpa only [Int.cast_neg] using extend_dual g hw bm hn
  exact Or.inr ⟨g,extend_dual v ys.2 bm hn⟩

end Piercing.Low


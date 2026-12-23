import Intervals
namespace Piercing.Grid

structure Good (r : Row) : Prop where
  low : 0 ≤ (r.L:ℝ)
  le : (r.L:ℝ) ≤ r.U
  upper : (r.U:ℝ) < M
  ha : 0 ≤ (r.a:ℝ)
  hb : 0 ≤ (r.b:ℝ)
  hc : 0 ≤ (r.c:ℝ)
  he : 0 ≤ (r.e:ℝ)
  hk : M ≤ (r.K:ℝ)
  sa : (r.a:ℝ)^2 ≤ (r.K:ℝ)^2
  sb : (r.b:ℝ)^2 ≤ (r.K:ℝ)^2
  sc : (r.c:ℝ)^2+(r.e:ℝ)^2 ≤ (r.K:ℝ)^2
  pos : 0 < (r.A:ℝ)
  ratio : M^2 ≤ (r.A:ℝ)*(M-r.U)
  ht : 0 ≤ (r.T:ℝ)
  root : (r.T:ℝ)^2 ≤ M^2-(r.U:ℝ)^2

theorem good_of_valid {r : Row} (h : r.valid = true) : Good r := by
  unfold Row.valid at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,m,n,p,q⟩ := of_decide_eq_true h
  constructor <;> norm_cast

structure Spec (r : Row) (D Y d R : ℝ) : Prop where
  hd : 0 ≤ d
  hr : M ≤ R
  hy : 0 ≤ Y
  dir : D^2+Y^2 = M^2
  first : d-M ≤ R
  low : min (M*d) ((r.L:ℝ)*d+M^2) ≤ M*R
  support : ∀ J : ℝ, 0 ≤ J → M*J ≤ Y*r.T - |D| * r.U → J*d+M^2 ≤ M*R
  virtual : M^2*(d^2+(r.A:ℝ)^2)-2*M*r.A*d*D ≤ (M*R+M*r.A)^2
  extra : M*(d-R) ≤ (r.A:ℝ)*(M+D)

structure Window (b : Box) (x : ℤ) (D Y : ℝ) : Prop where
  lo : (x:ℝ) ≤ D
  hi : D ≤ b.w
  sin : (b.Y:ℝ) ≤ Y

variable {r : Row} {b : Box} {x : ℤ} {D Y d R : ℝ}

set_option maxHeartbeats 1000000 in
theorem bound_box (g : Good r) (s : Spec r D Y d R) (h : b.valid r x = true)
    (hx : (x:ℝ) ≤ D) (hw : D ≤ (b.w:ℝ)) : Window b x D Y ∧ Bounds r b d R := by
  unfold Box.valid at h
  have e : (x:ℝ) ≤ b.w ∧ -(b.V:ℝ) ≤ x ∧ (b.w:ℝ) ≤ b.V ∧ 0 ≤ (b.Y:ℝ) ∧
      (b.Y:ℝ)^2 ≤ M^2-(b.V:ℝ)^2 ∧ 0 ≤ (b.J:ℝ) ∧ (b.J:ℝ) ≤ M ∧
      ((b.J:ℝ) = 0 ∨ M*b.J ≤ (b.Y:ℝ)*r.T - (b.V:ℝ)*r.U) ∧ 0 ≤ (b.Z:ℝ) ∧
      (b.Z:ℝ)^2 ≤ M^2-(b.w:ℝ)^2 := by exact_mod_cast of_decide_eq_true h
  obtain ⟨_,a,bw,y0,y2,j0,jm,hj,_,z⟩ := e
  have hav : |D| ≤ (b.V:ℝ) := abs_le.mpr ⟨a.trans hx,hw.trans bw⟩
  have hsq := pow_le_pow_left₀ (abs_nonneg D) hav 2
  rw [sq_abs] at hsq
  have hy : (b.Y:ℝ) ≤ Y := by nlinarith only [s.hy,s.dir,hsq,y2]
  have hu := g.low.trans g.le
  refine ⟨⟨hx,hw,hy⟩,?_,pow_le_pow_left₀ j0 jm 2,?_,s.low,
    pow_le_pow_left₀ g.low (g.le.trans g.upper.le) 2,?_,?_⟩
  · rcases hj with e|e
    · rw [e,zero_mul,zero_add,sq]
      exact mul_le_mul_of_nonneg_left s.hr base_pos.le
    apply s.support _ j0
    exact e.trans (sub_le_sub (mul_le_mul_of_nonneg_right hy g.ht)
      (mul_le_mul_of_nonneg_right hav hu))
  · linarith only [mul_le_mul_of_nonneg_left s.first base_pos.le]
  · have h1 := mul_le_mul_of_nonneg_left z (sq_nonneg (r.A:ℝ))
    have h2 := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (mul_nonneg base_pos.le g.pos.le) s.hd)
    linarith only [s.virtual,h1,h2]
  · exact add_nonneg (mul_nonneg base_pos.le (base_pos.le.trans s.hr))
      (mul_nonneg base_pos.le g.pos.le)

def Accept (p k d R : ℝ) := M^2*(d^2+k)-2*d*M*p ≤ (M*R)^2
def Hit (r : Row) (D Y d R : ℝ) :=
  Accept (-(r.a:ℝ)*D) ((r.a:ℝ)^2) d R ∨
  Accept ((r.b:ℝ)*D) ((r.b:ℝ)^2) d R ∨
  Accept ((r.c:ℝ)*D+r.e*Y) ((r.c:ℝ)^2+(r.e:ℝ)^2) d R

theorem hit_of_fits (g : Good r) (w : Window b x D Y) (hd : 0 ≤ d)
    {i : ℕ} (h : Fits (pair r b x i).1 (pair r b x i).2 d R) : Hit r D Y d R := by
  have up {p q k : ℝ} (le : p ≤ q) (h' : Accept p k d R) : Accept q k d R :=
    le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left le
      (mul_nonneg (mul_nonneg (by norm_num) hd) base_pos.le)) _) h'
  match i with
  | 0 =>
    left
    simp only [Fits,pair,Int.cast_mul,Int.cast_neg,Int.cast_pow] at h
    exact up (mul_le_mul_of_nonpos_left w.hi (neg_nonpos.mpr g.ha)) h
  | 1 =>
    right; left
    simp only [Fits,pair,Int.cast_mul,Int.cast_pow] at h
    exact up (mul_le_mul_of_nonneg_left w.lo g.hb) h
  | _+2 =>
    right; right
    simp only [Fits,pair,Int.cast_mul,Int.cast_pow,Int.cast_add] at h
    exact up (add_le_add (mul_le_mul_of_nonneg_left w.lo g.hc)
      (mul_le_mul_of_nonneg_left w.sin g.he)) h

#print axioms bound_box
#print axioms hit_of_fits
end Piercing.Grid


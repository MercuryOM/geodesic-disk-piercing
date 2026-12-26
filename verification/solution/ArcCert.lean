import Curvature
open Set
noncomputable section
namespace Piercing.Simplified.Arc
variable {a b t x y A B u v r w d : ℝ}

variable (p : Patch)

def Endpoint (p : Patch) (t : ℝ) := p.loss t ^2 ≤ p.sq ∧ p.OK t

theorem endpoint {L : ℝ} (sq : p.loss t^2 ≤ p.sq) (le : p.lam t ≤ L)
    (ok : Test (p.dot t) (p.loss t) L p.sq) : Endpoint p t := by
  refine ⟨sq,?_⟩
  unfold Patch.OK Test
  unfold Test at ok
  exact (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr sq)).trans ok

def Ready (p : Patch) (a b : ℝ) :=
  0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ p.sx ≤ 0 ∧ 0 ≤ p.sy ∧ 0 ≤ p.loss a ∧ p.loss b ≤ 1.001 ∧
  Safe p.s0 p.sx p.sy p.base 0 0 p.sq ∧ Safe p.s0 p.sx p.sy 0 p.ax p.ay p.sq ∧
  Safe p.s0 p.sx p.sy 0 p.bx p.by' p.sq

theorem component (ok : Ready p a b) (left : Endpoint p a) (right : Endpoint p b)
    (safe : Safe p.s0 p.sx p.sy B u v p.sq)
    (bound : ∀ t, line B u v t ≤ p.lam t) (ht : a ≤ t) (hb : t ≤ b) :
    Test (p.dot t) (p.loss t) (line B u v t) p.sq := by
  obtain ⟨ha,ab,b1,xn,yp,lo,hi,_⟩ := ok
  have c (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ curvature p.s0 B p.sq
      (line p.s0 p.sx p.sy) (slope p.sx p.sy) (line B u v) (slope u v) r := by
    have rp := ha.trans hr.1
    have rh := hr.2.trans b1
    apply safe_curvature safe rp rh
    · unfold line;unfold Patch.loss at lo
      linarith only [lo,mul_le_mul_of_nonpos_left (x_dec ha hr.1) xn,
        mul_le_mul_of_nonneg_left (y_inc ha hr.1 rh) yp]
    unfold line;unfold Patch.loss at hi
    linarith only [hi,mul_le_mul_of_nonpos_left (x_dec rp hr.2) xn,
      mul_le_mul_of_nonneg_left (y_inc rp hr.2 b1) yp]
  have e {z : ℝ} (h : Endpoint p z) :
      price p.sq (line p.s0 p.sx p.sy) (line B u v) z ≤ 2*(p.px*X z+p.py*Y z) := by
    have b := (mul_le_mul_of_nonneg_right (bound z) (sub_nonneg.mpr h.1)).trans h.2
    change 2*p.loss z+line B u v z*(p.sq-p.loss z^2) ≤ 2*p.dot z
    linarith only [b]
  have g := homogeneous (formula p.sq p.s0 p.sx p.sy B u v) ha ab c (e left) (e right) ht hb
  change 2*p.loss t+line B u v t*(p.sq-p.loss t^2) ≤ 2*p.dot t at g
  unfold Test
  linarith only [g]

theorem certified (ok : Ready p a b) (left : Endpoint p a) (right : Endpoint p b)
    (ht : a ≤ t) (hb : t ≤ b) : p.OK t := by
  obtain ⟨_,_,_,_,_,_,_,c,f,s⟩ := id ok
  have l := component p ok left right c (fun z => by
    simp only [line,zero_mul,add_zero];exact le_max_left _ _) ht hb
  have m := component p ok left right f (fun z => by
    rw [line,zero_add];exact le_trans (le_max_left _ _) (le_max_right _ _)) ht hb
  have r := component p ok left right s (fun z => by
    rw [line,zero_add];exact le_trans (le_max_right _ _) (le_max_right _ _)) ht hb
  unfold Patch.OK Patch.lam
  rcases max_choice p.base (max (p.first t) (p.second t)) with g|g
  · rw [g];simpa only [line,zero_mul,add_zero] using l
  rw [g]
  rcases max_choice (p.first t) (p.second t) with h|h
  · rw [h];simpa only [line,zero_add,Patch.first] using m
  rw [h];simpa only [line,zero_add,Patch.second] using r

#print axioms certified
end Piercing.Simplified.Arc

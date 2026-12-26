import Against
import ArcTaylor
import ShortPath
open Real Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Inside
structure Level (r m : ℝ) : Prop where
  lo : 2.5 ≤ r
  hi : r ≤ 2.8
  left : 55.9 ≤ m
  right : m ≤ 60
  eq : r = 5*co m

variable {u : Plane} {r m z x T : ℝ} {A : Room}
def baseTest (z r T x : ℝ) := r^2-z^2 < 2*T*(r*co x-z)

theorem baseNumber (h : Level r m) (hp : 0 < z) (hz : z ≤ 1)
    (low : min 4 (2.5*(1+z)) ≤ T) (high : T ≤ 4)
    (hx : |x| ≤ 48.5 ∨ (z ≤ 5/16 ∧ |x| < m) ∨ (T < 4 ∧ |x| ≤ 55.9)) :
    baseTest z r T x := by
  have hr := h.lo
  have hi := h.hi
  have pos : 0 < r := by linarith
  have t : 2.5 ≤ T := (le_min (by norm_num) (by linarith)).trans low
  have bounds : 0.6625 < co 48.5 := cosL485
  have less (l : z ≤ 3/5) (f : 0.56 < co x) : baseTest z r T x := by
    have le : 2.5*(1+z) ≤ T := by rwa [min_eq_right (by linarith)] at low
    have g : 0 < r*co x-z := by nlinarith
    unfold baseTest
    linarith only [upperSmall z r hp.le l hr hi,mul_le_mul_of_nonneg_right le g.le,
      mul_lt_mul_of_pos_left f (show 0 < (1+z)*r by positivity)]
  have full (l : 3/5 ≤ z) (f : 0.6625 < co x) : baseTest z r T x := by
    have le : 4 ≤ T := by rwa [min_eq_left (by linarith)] at low
    rw [show T=4 by linarith]
    unfold baseTest
    linarith only [upperLarge z r hp.le hz hr hi,mul_lt_mul_of_pos_left f pos]
  rcases hx with a|⟨a,b⟩|⟨a,b⟩
  · have f := bounds.trans_le (co_small a (by norm_num))
    rcases le_total z (3/5) with l|l
    · exact less l (by linarith)
    exact full l f
  · have f : co m < co x := by
      rw [← co_abs x];apply cos_lt_cos_of_nonneg_of_le_pi
      · exact rad_zero ▸ rad_le (abs_nonneg _)
      · exact (rad_le (by linarith [h.right] : m ≤ 180)).trans_eq rad_pi
      exact rad_lt b
    have le : 2.5*(1+z) ≤ T := by rwa [min_eq_right (by linarith)] at low
    have g : r^2 < 5*r*co x := by
      linarith only [mul_lt_mul_of_pos_left f pos,congrArg (fun s => r*s) h.eq]
    have gt : 0 < r*co x-z := by nlinarith
    unfold baseTest
    linarith only [mul_le_mul_of_nonneg_right le gt.le,
      mul_lt_mul_of_pos_left g (by linarith : 0 < 1+z),
      mul_le_mul_of_nonneg_left (by nlinarith : 5+4*z ≤ r^2) hp.le]
  have zz : z ≤ 3/5 := by
    rcases min_le_iff.mp low with l|l <;> linarith
  exact less zz (by linarith only [cosL559,co_small b (by norm_num)])

def spot (A : Room) (r : ℝ) (u : Plane) := loc A (r • u)
def err (C : Target A) (r x : ℝ) := d A.P C.c (spot A r (rot C.u x))-C.r

theorem spot_mem (h : Level r m) (hu : ‖u‖ = 1) : spot A r u ∈ A.P := by
  have p : 0 < r := by linarith [h.lo]
  apply A.mem
  rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos p]
  linarith [h.hi]

theorem prefix_point (C : Target A) (tp : 0 < T) (tb : T ≤ 4)
    (td : T*A.ρ ≤ d A.P A.o C.c) :
    spot A T C.u ∈ A.P ∧ d A.P C.c (spot A T C.u) = d A.P A.o C.c - T*A.ρ := by
  have pre : ∀ a : ℝ, 0 ≤ a → a < T*A.ρ → A.o+a • C.u ∈ interior A.P := by
    intro a ha lt
    apply interior_maximal (ball_subset_closedBall.trans A.ball) isOpen_ball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,C.hu,mul_one,
      Real.norm_eq_abs,abs_of_nonneg ha]
    exact lt.trans_le (mul_le_mul_of_nonneg_right tb A.pos.le)
  obtain ⟨mem,_,eq⟩ := A.radial.truncate A.hp A.ho C.mem C.dir (mul_pos tp A.pos) td pre
  rw [spot,loc_smul,d_symm]
  exact ⟨mem,by linarith⟩

theorem via (C : Target A) (hu : ‖u‖ = 1) (hT : 0 < T) (t4 : T ≤ 4)
    (td : T*A.ρ ≤ d A.P A.o C.c) (hr : 0 ≤ r) (hb : r ≤ 4) :
    d A.P C.c (spot A r u)-C.r ≤ (C.z-T+dist (T • C.u) (r • u))*A.ρ := by
  obtain ⟨hm,eq⟩ := prefix_point C hT t4 td
  have point (v : Plane) (hv : ‖v‖ = 1) (t : ℝ) (ht : 0 ≤ t) (h : t ≤ 4) :
      dist A.o (spot A t v) ≤ 4*A.ρ := by
    rw [spot,loc_smul,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ht A.pos.le)]
    exact mul_le_mul_of_nonneg_right h A.pos.le
  have g := Simplified.chord A.ball (point C.u C.hu T hT.le t4) (point u hu r hr hb)
  have m : spot A r u ∈ A.P := by simpa using g end_mem
  have tr := d_triangle A.hp C.mem hm m
  rw [g.eq_dist,eq] at tr
  have id : dist (spot A T C.u) (spot A r u) = A.ρ * dist (T • C.u) (r • u) := by
    rw [spot,spot,loc,loc,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos A.pos,dist_eq_norm]
  linarith only [tr,id,C.exc]

theorem via_test (C : Target A) (h : Level r m) (ht : 2.5 ≤ T) (tb : T ≤ 4)
    (td : T*A.ρ ≤ d A.P A.o C.c) (test : baseTest C.z r T x) :
    err C r x < 0 := by
  have cmp : dist (T • C.u) (r • rot C.u x) < T-C.z := by
    have pos : 0 < T-C.z := by linarith [C.le]
    have g : dist (T • C.u) (r • rot C.u x)^2 < (T-C.z)^2 := by
      rw [dist_eq_norm,norm_sub_sq_real,Basis.norm_axis C.hu,Basis.norm_axis (unit C.hu x),
        real_inner_smul_left,real_inner_smul_right,dot_rot C.hu]
      unfold baseTest at test
      linarith only [test]
    nlinarith only [g,pos,dist_nonneg (x:=T • C.u) (y:=r • rot C.u x)]
  exact lt_of_le_of_lt (via C (unit C.hu x) (by linarith : 0 < T) tb td
    (by linarith [h.lo] : 0 ≤ r) (by linarith [h.hi]))
    (mul_neg_of_neg_of_pos (by linarith only [cmp]) A.pos)

theorem basic (C : Target A) (h : Level r m)
    (hx : |x| ≤ 48.5 ∨ (C.z ≤ 5/16 ∧ |x| < m) ∨ (d A.P A.o C.c < 4*A.ρ ∧ |x| ≤ 55.9)) :
    err C r x < 0 := by
  let T := min 4 (d A.P A.o C.c/A.ρ)
  have low : min 4 (2.5*(1+C.z)) ≤ T :=
    le_min (min_le_left _ _) ((le_div_iff₀ A.pos).mpr C.deep)
  have hi : T ≤ 4 := min_le_left _ _
  have h1 : 2.5 ≤ T := (le_min (by norm_num) (by linarith [C.hz])).trans low
  apply via_test C h h1 hi ((le_div_iff₀ A.pos).mp (min_le_right _ _))
  apply baseNumber h C.hz C.le low hi
  exact hx.imp_right (fun g => g.imp_right (fun a =>
    ⟨lt_of_le_of_lt (min_le_right _ _) ((div_lt_iff₀ A.pos).mpr a.1),a.2⟩))

#print axioms basic
#print axioms via_test
end Piercing.Inside

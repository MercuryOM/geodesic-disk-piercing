import ArcCross
open Real Set
open scoped RealInnerProductSpace
namespace Piercing.Inside
variable {A : Room} {C E : Target A} {σ q φ r m z z' : ℝ}

/-- Strict coverage up to the four facing-width bounds. -/
def Row (r m q z' φ : ℝ) :=
  (r = 2.8 ∧ 5/16 < z' ∧ φ < 60-q/3) ∨
  (r = 2.8 ∧ φ < 62.05-q/2) ∨
  (5/16 < z' ∧ φ < 60+(60-m)/2-q/2) ∨
  (φ < 60+2*(60-m)-q)

theorem row_range (h : Level r m) (qp : 0 < q) (lo : 48.5 ≤ φ) (row : Row r m q z' φ) :
    q ≤ 34.5 ∧ φ+q ≤ 83 ∧ φ ≤ 68.2 := by
  have hl := h.left
  rcases row with ⟨_,_,f⟩|⟨_,f⟩|⟨_,f⟩|f <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem row_far (h : Level r m) (qp : 0 < q) (lo : 48.5 ≤ φ) (row : Row r m q z' φ) :
    1 < r*co (φ+q)+4*(1-co q) := by
  have l := h.left
  have t := h.right
  have p : 0 ≤ r := by linarith [h.lo]
  have shift (x : ℝ) (a : φ+q ≤ x) (b : x ≤ 180) :
      r*co x ≤ r*co (φ+q) := mul_le_mul_of_nonneg_left
    (co_anti (by linarith) b a) p
  rcases row with ⟨e,_,f⟩|⟨e,f⟩|⟨_,f⟩|f
  · have g := shift (60+2*q/3) (by linarith) (by linarith)
    rw [e] at g ⊢
    linarith only [g,first_far qp.le (by linarith)]
  · have g := shift (62.05+q/2) (by linarith) (by linarith)
    have a : 1.25 ≤ r*co 62.05 := by rw [e];linarith [cosL6205]
    linarith only [g,middle_far qp.le (by linarith) (by norm_num) le_rfl h.lo h.hi a]
  · have g := shift (60+(60-m)/2+q/2) (by linarith) (by linarith)
    linarith only [g,middle_far qp.le (by linarith) (by linarith) (by linarith) h.lo h.hi
      (varied l t h.eq).1]
  have g := shift (60+2*(60-m)) (by linarith) (by linarith)
  have cq : co q ≤ 1 := cos_le_one _
  linarith only [g,(varied l t h.eq).2,cq]

theorem row_near (h : Level r m) (qp : 0 < q) (lo : 48.5 ≤ φ)
    (zp : 5/16 < z) (zh : z ≤ 1) (zp' : 0 < z') (row : Row r m q z' φ)
    (weak : 8*(r*co φ-z) ≤ r^2-z^2) :
    r*(co φ-co (φ+q)) < z*(1+co (φ+q))+z'*(1+co φ) := by
  have a := h.lo
  have b := h.hi
  have l := h.left
  have hr : 0 < r+z := by linarith
  have f (d : ℝ) (up : φ+q ≤ d) (dh : d ≤ 180) : co d ≤ co (φ+q) :=
    co_anti (by linarith) dh up
  have fc (d : ℝ) (up : φ ≤ d) (dh : d ≤ 180) : co d ≤ co φ :=
    co_anti (by linarith) dh up
  have hi := row_range h qp lo row
  have short (h : φ ≤ 51) := loss87 z r (co φ) (by linarith) a b
    (cosL51.le.trans (fc _ h (by norm_num))) weak
  have clean (hc : (r-z)/8 < co (φ+q)) :
      r*(co φ-co (φ+q)) < z*(1+co (φ+q))+z'*(1+co φ) := by
    have pos : 0 < 1+co φ := by linarith [cosL682,fc 68.2 hi.2.2 (by norm_num)]
    linarith only [weak,mul_lt_mul_of_pos_left hc hr,mul_pos zp' pos]
  by_cases left : (r=2.8 ∧ 5/16 < z' ∧ φ<60-q/3) ∨
      (5/16 < z' ∧ φ<60+(60-m)/2-q/2)
  · have z5 : 5/16 < z' := left.elim (fun a => a.2.1) And.left
    have fp : φ ≤ 62.05 := by rcases left with ⟨_,_,u⟩|⟨_,u⟩ <;> linarith
    have slope (k c : ℝ) (hc : c ≤ co φ) (hk : 0 ≤ k)
        (ratio : 3.8*k ≤ (5/16)*(1+c)) (bound : (r-z)/8-k < co (φ+q)) :
        r*(co φ-co (φ+q)) < z*(1+co (φ+q))+z'*(1+co φ) := by
      have p : 0 ≤ 1+co φ := by linarith [fc _ fp (by norm_num),cosL6205]
      linarith only [weak,mul_lt_mul_of_pos_left bound hr,ratio,hc,
        mul_le_mul_of_nonneg_right z5.le p,mul_le_mul_of_nonneg_right (by linarith : r+z ≤ 3.8) hk]
    rcases le_or_gt (φ+q) 78 with h0|h0
    · exact slope 0.12 0.46 (by linarith [fc _ fp (by norm_num),cosL6205])
        (by norm_num) (by norm_num) (by linarith [cosL78,f _ h0 (by norm_num)])
    have sh : φ ≤ 51 := by rcases left with ⟨_,_,u⟩|⟨_,u⟩ <;> linarith
    exact slope 0.13 0.62 (by linarith [fc _ sh (by norm_num),cosL51])
      (by norm_num) (by norm_num) (by linarith [short sh,cosL83,f 83 hi.2.1 (by norm_num)])
  apply clean
  rcases le_or_gt (φ+q) 71.1 with h0|h0
  · linarith only [f _ h0 (by norm_num),cosL711,b,zp]
  have upper : φ < 62.05-q/2 := by
    rcases row with g|⟨_,g⟩|g|g
    · exact (left (.inl g)).elim
    · exact g
    · exact (left (.inr g)).elim
    linarith
  rcases le_total 51 φ with h1|h1
  · have zz := loss78 z r (co φ) (by linarith) a b
      (cosL53.le.trans (fc _ (by linarith) (by norm_num))) weak
    linarith only [f 73.1 (by linarith) (by norm_num),cosL731,b,zz]
  linarith only [f 75.6 (by linarith) (by norm_num),cosL756,b,short h1]

theorem row_hit (h : Level r m) (a : Against C E σ q) (heavy : 5/16 < C.z)
    (lo : 0 ≤ φ) (row : Row r m q E.z φ) : err C r (σ*φ) < 0 := by
  have abs : |σ*φ| = φ := by rcases a.sign with e|e <;> simp [e,abs_of_nonneg lo]
  rcases le_or_gt φ 48.5 with small|large
  · exact basic C h (.inl (abs.trans_le small))
  have qp := a.pos
  have l := h.left
  obtain ⟨hq,hy,_⟩ := row_range h qp large.le row
  rcases lt_or_ge (d A.P A.o C.c) (4*A.ρ) with sh|deep
  · have p := a.meet.tip
    rw [a.dot,← sub_eq_add_neg] at p
    have q0 : 0 ≤ 1-co q := sub_nonneg.mpr (cos_le_one _)
    have q1 : C.z+E.z ≤ 4*(1-co q) := by
      apply le_of_mul_le_mul_right _ A.pos
      linarith only [p,mul_le_mul_of_nonneg_right sh.le q0]
    have q2 : 22 < q := by
      by_contra! b
      linarith [co_anti qp.le (by norm_num) b,cosL22,E.hz]
    have q3 (b : 5/16 < E.z) : 32 < q := by
      by_contra! e
      linarith [co_anti qp.le (by norm_num) e,cosL32]
    apply basic C h
    refine .inr (.inr ⟨sh,abs.trans_le ?_⟩)
    rcases row with ⟨_,g,k⟩|⟨_,k⟩|⟨g,k⟩|k
    · linarith [q3 g]
    · linarith
    · linarith [q3 g]
    linarith
  by_cases ok : baseTest C.z r 4 (σ*φ)
  · exact via_test C h (by norm_num) le_rfl deep ok
  unfold baseTest at ok
  rw [co_sign a.sign] at ok
  exact cross_test a h hq large.le hy deep
    (row_near h qp large.le heavy C.le E.hz row (by linarith)) (row_far h qp large.le row)

#print axioms row_hit
end Piercing.Inside

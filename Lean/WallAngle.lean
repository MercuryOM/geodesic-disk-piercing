import Wall
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {x v e n : Plane} {k h : ℝ}

theorem norm_estimate (hk : 0 ≤ k) (h1 : k < h) (h2 : h ≤ 1/2) {t d : ℝ}
    (ht : t^2 + h^2 = 1) (hd : d^2 + k^2 = 1) (sign : t*d ≤ 0) :
    2+2*(-h*k+t*d) ≤ (16/15*h)^2 := by
  have sqt : |t|^2 + h^2 = 1 := by rw [sq_abs,ht]
  have h0 := hk.trans h1.le
  have tu : |t| ≤ 1 := by nlinarith only [sqt,sq_nonneg h]
  have tl : 0.86 ≤ |t| := by nlinarith only [sqt,h0,h2,abs_nonneg t]
  have du : |d| ≤ 1 := by nlinarith only [hd,sq_nonneg k,sq_abs d]
  have dl : 1-k^2 ≤ |d| := by
    nlinarith only [hd,du,abs_nonneg d,sq_abs d]
  have s : t*d = -(|t| * |d|) := by rw [← abs_mul,abs_of_nonpos sign,neg_neg]
  have pr : -h*k+t*d ≤ -|t| := by
    linarith only [s,mul_le_mul_of_nonneg_left dl (abs_nonneg t),
      mul_le_mul_of_nonneg_right tu (sq_nonneg k),mul_le_mul_of_nonneg_right h1.le hk]
  linarith only [pr,sqt,mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tu),
    sub_nonneg.mpr tu]

theorem angle (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) (he : ‖e‖ = 1) (hn : ‖n‖ = 1)
    (fan : InFan x v e) (hk : 0 ≤ k) (ev : -⟪v,e⟫ = k) (en : ⟪n,e⟫ = h)
    (h1 : k < h) (h2 : h ≤ 1/2) (pr : 1/2+h < ⟪x,n⟫) :
    ‖n+v‖ ≤ 16/15*h ∧ 1/2 < -⟪x,v⟫ := by
  have h0 := hk.trans h1.le
  have h3 := real_inner_le_norm x e
  rw [hx,he,mul_one] at h3
  have tx := dot_frame x n he
  rw [en] at tx
  have s : 0 < det2 e x * det2 e n := by
    linarith only [tx,pr,mul_le_mul_of_nonneg_right h3 h0]
  have f := Mid.turn_sign fan
  have ht := unit_lagrange hn he
  have hd := unit_lagrange hv he
  rw [en] at ht
  rw [show ⟪v,e⟫ = -k by linarith only [ev],neg_sq] at hd
  have vle : (det2 e n)^2 ≤ (det2 e v)^2 := by
    linarith only [hd,ht,pow_le_pow_left₀ hk h1.le 2]
  have signs : det2 e n * det2 e v ≤ 0 ∧ det2 e x * (det2 e n+det2 e v) ≤ 0 := by
    rcases mul_pos_iff.mp s with ⟨a,b⟩|⟨a,b⟩
    · have d := nonpos_of_mul_nonpos_right f a
      exact ⟨mul_nonpos_of_nonneg_of_nonpos b.le d,
        mul_nonpos_of_nonneg_of_nonpos a.le (by nlinarith only [vle,d,b])⟩
    have d : 0 ≤ det2 e v := by by_contra! h;exact (mul_pos_of_neg_of_neg a h).not_ge f
    exact ⟨mul_nonpos_of_nonpos_of_nonneg b.le d,
      mul_nonpos_of_nonpos_of_nonneg a.le (by nlinarith only [vle,d,b])⟩
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [norm_add_sq_real,hn,hv,dot_frame n v he,en,show ⟪v,e⟫ = -k by linarith only [ev]]
    linarith only [norm_estimate hk h1 h2 ht hd signs.1]
  have tv := dot_frame x v he
  rw [show ⟪v,e⟫ = -k by linarith only [ev]] at tv
  linarith only [tx,tv,pr,signs.2,hk,mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr h1.le)]

#print axioms angle
end Piercing.Long


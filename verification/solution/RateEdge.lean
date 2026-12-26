import EdgeCalc
noncomputable section
namespace Piercing.Simplified
def penalty (L x : ℝ) := max 0 ((1-L^2)*x^2-2*L*x-1)
variable {L x y a b u v : ℝ}

theorem penalty_combo (hl : 0 ≤ L) (hh : L < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u+v=1) (hx : 0 ≤ x)
    (le : x ≤ u*a+v*b) :
    penalty L x ≤ u*penalty L a + v*penalty L b := by
  let Q := fun z : ℝ => (1-L^2)*z^2-2*L*z-1
  have pos : 0 ≤ 1-L^2 := by nlinarith
  have eq : u*Q a+v*Q b-Q (u*a+v*b) = u*v*((1-L^2)*(a-b)^2) := by
    unfold Q
    linarith only [congrArg (fun z => z*((1-L^2)*(u*a^2+v*b^2)-1)) sum,
      congrArg (fun z => z) sum]
  have upper : Q (u*a+v*b) ≤ u*penalty L a+v*penalty L b := by
    have qa : Q a ≤ penalty L a := le_max_right _ _
    have qb : Q b ≤ penalty L b := le_max_right _ _
    linarith only [eq,mul_le_mul_of_nonneg_left qa hu,mul_le_mul_of_nonneg_left qb hv,
      mul_nonneg (mul_nonneg hu hv) (mul_nonneg pos (sq_nonneg (a-b)))]
  have h : 0 ≤ u*penalty L a+v*penalty L b := add_nonneg
    (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _))
  refine max_le h ?_
  by_cases m : 0 ≤ (1-L^2)*x-2*L
  · have n := mul_nonneg (sub_nonneg.mpr le) (add_nonneg m
      (mul_nonneg pos (hx.trans le)))
    unfold Q at upper
    linarith only [upper,n]
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos hx (le_of_not_ge m)]

namespace Line2
variable (s : Line2) {p q t l r : ℝ}
def AtRate (p q L t : ℝ) :=
  s.distAt p q t ≤ min (s.distAt 0 0 t) (1+L*s.distAt 0 0 t)
def RateCert (p q L t z : ℝ) :=
  0 ≤ z ∧ z^2 ≤ s.xAt t^2+s.yAt t^2 ∧
  (s.xAt t-p)^2+(s.yAt t-q)^2 ≤ z^2 ∧
  (s.xAt t-p)^2+(s.yAt t-q)^2 ≤ (1+L*z)^2

theorem of_cert {z : ℝ} (hl : 0 ≤ L) (h : s.RateCert p q L t z) : s.AtRate p q L t := by
  obtain ⟨hn,hz,hw,hw'⟩ := h
  have e : z ≤ s.distAt 0 0 t := by
    apply le_of_sq_le_sq _ (len_nn _ _)
    simpa only [distAt,sub_zero,len_sq] using (show z^2 ≤ len (s.xAt t) (s.yAt t)^2 by
      rw [len_sq];exact hz)
  exact le_min ((len_le ⟨hn,hw⟩).trans e)
    ((len_le ⟨by positivity,hw'⟩).trans (by gcongr))

theorem diff_sq (p q t : ℝ) : s.distAt p q t^2 - s.distAt 0 0 t^2 =
    p^2+q^2-2*(p*s.xAt t+q*s.yAt t) := by
  unfold distAt
  rw [len_sq,len_sq];ring

theorem rate_segment (lo : l ≤ t) (hi : t ≤ r) (hl : 0 ≤ L) (hh : L < 1)
    (h1 : s.AtRate p q L l) (h2 : s.AtRate p q L r) : s.AtRate p q L t := by
  have eq (z : ℝ) : s.AtRate p q L z ↔
      p^2+q^2-2*(p*s.xAt z+q*s.yAt z) + penalty L (s.distAt 0 0 z) ≤ 0 := by
    rw [AtRate,nearRate L (s.distAt 0 0 z) (s.distAt p q z) hl hh (len_nn _ _) (len_nn _ _),diff_sq]
    rfl
  obtain ⟨u,v,hu,hv,sum,at'⟩ := weights lo hi
  rw [eq] at h1 h2 ⊢
  have e := penalty_combo (x:=s.distAt 0 0 t) hl hh hu hv sum (len_nn _ _) (s.combo 0 0 hu hv sum at')
  unfold xAt yAt at h1 h2 ⊢
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos hu h1,mul_nonpos_of_nonneg_of_nonpos hv h2,
    congrArg (fun z => z*(p^2+q^2-2*(p*s.x+q*s.y))) sum,
    congrArg (fun z => z*(p*s.a+q*s.b)) at']

#print axioms rate_segment
end Line2
end Piercing.Simplified

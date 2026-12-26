import Options
import LocalScalar
namespace Piercing.Simplified
open Piercing.Right
variable {R C S W H V D x y a b l t z : ℝ}

theorem rootG (R z b E t U a : ℝ) (e : E=R-1) (e1 : 1 ≤ E) (ae : a^2=E)
    (tp : 1 ≤ t) (tl : t ≤ 2*a) (te : t=b/2+U)
    (ue : U^2=E+(E-1)*z^2/2-z^4/4) (cost : t^2-b*t+1-(R-z^2)=0) :
    (2-z^2)*t^2+z^2 ≤ 2*t*(a+b/2-z^2*(b/2-z^2/(2*t))) := by
  have g : 2*t*(U-a) ≤ (E-1)*z^2 := by
    rcases le_total U a with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h)).trans
        (mul_nonneg (sub_nonneg.mpr e1) (sq_nonneg z))
    linarith only [sq_nonneg (U-a),ue,ae,sq_nonneg (z^2),mul_le_mul_of_nonneg_right tl (sub_nonneg.mpr h)]
  have h : 2*t*(z^2/(2*t)) = z^2 := mul_div_cancel₀ _ (by linarith)
  linarith only [g,congrArg (fun x => z^2*x) cost,congrArg (fun x => z^2*x) h,
    congrArg (fun x => t*x) te,congrArg (fun x => z^2*x) e]

theorem b_range {s : ℝ} (big : 2 < R) (se : s^2 = R) (ps : 0 < s)
    (bp : 0 ≤ b) (be : b^2=z^2*(2*R-z^2)) (zp : 0 ≤ z) (zh : z^2 ≤ 1/2) :
    0.66*s*z ≤ b/2 ∧ b/2 ≤ 0.7075*s*z := by
  have h0 : (s*z)^2=R*z^2 := by rw [mul_pow,se]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_assoc,mul_pow,h0]
    linarith only [be,mul_nonneg (sq_nonneg z) (show 0 ≤ 0.2576*R-z^2 by linarith)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_assoc,mul_pow,h0]
  linarith only [be,sq_nonneg (z^2),mul_nonneg (show 0 ≤ R by linarith) (sq_nonneg z)]

namespace Scene
variable (g : Scene R C S W H V D)
include g
theorem near_normal (sp : 0 ≤ S) (big : 2 < R)
    (zp : 0 ≤ z) (zh : z^2 ≤ 1/2) (ze : z^2=R-R*C) :
    Normal R C S V (1-z^2) (Real.sqrt (R-1)+Real.sqrt R*(0.708*z-0.44*z^3)) := by
  let E := R-1
  let b := R*S
  let s := Real.sqrt R
  let a := Real.sqrt E
  let U := Real.sqrt (E+(E-1)*z^2/2-z^4/4)
  let t := b/2+U
  have e1 : 1 ≤ E := by unfold E;linarith
  have bp : 0 ≤ b := mul_nonneg g.rp.le sp
  have be : b^2 = z^2*(2*R-z^2) := by rw [ze];exact g.be
  have se : s^2 = R := Real.sq_sqrt g.rp.le
  have ps : 0 < s := Real.sqrt_pos.mpr g.rp
  have ae : a^2 = E := Real.sq_sqrt (by linarith)
  have up : 0 ≤ U := Real.sqrt_nonneg _
  have ue : U^2 = E+(E-1)*z^2/2-z^4/4 := Real.sq_sqrt (by nlinarith [sq_nonneg z])
  obtain ⟨tp,tl⟩ := rootL R z b E t U big g.hi rfl zp zh bp be up ue rfl
  have te : t = b/2+U := rfl
  have cost : t^2-b*t+1-(R-z^2) = 0 := by
    rw [te];unfold E at ue;linarith only [ue,be]
  obtain ⟨bl,bu⟩ := b_range big se ps bp be zp zh
  have g1 := rootG R z b E t U a rfl e1 ae tp tl te ue cost
  have g2 := rootY R z b t U s big zp zh ps se tp te up (by rw [ue];unfold E;ring) bl
  have k : a+b/2-z^2*(b/2-z^2/(2*t)) ≤ a+s*(0.708*z-0.44*z^3) := by
    linarith only [bu,mul_le_mul_of_nonneg_left bl (sq_nonneg z),
      mul_le_mul_of_nonneg_left g2 (sq_nonneg z),mul_nonneg ps.le zp,
      mul_nonneg (mul_nonneg ps.le zp) (sq_nonneg z)]
  apply g.normal sp (show 0 < t by linarith)
  · unfold b at cost;linarith only [cost,ze]
  change _ ≤ 2*t*(a+s*(0.708*z-0.44*z^3))
  linarith only [g1,mul_le_mul_of_nonneg_left k (show 0 ≤ t by linarith)]

#print axioms near_normal
end Scene
end Piercing.Simplified

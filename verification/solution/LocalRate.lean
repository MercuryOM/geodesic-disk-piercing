import LNumbers
import Envelope
import FanChoice
import SupportPlane
open Set
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w e : Plane} {ρ B h H : ℝ} {F : Plane → Plane}

theorem within_gap {g : Plane} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hg : ‖g‖ = 1) (hd : 0 < det2 u v) (fan : InFan u v (-e))
    (ax : |⟪u,e⟫| ≤ H) (bx : |⟪v,e⟫| ≤ H) (fx : H ≤ ⟪g,e⟫) :
    InFan u v (-g) := by
  have formula (a b : Plane) :
      det2 a b = ⟪a,e⟫*det2 e b - ⟪b,e⟫*det2 e a := by
    have eq : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,he];norm_num
    calc
      _ = det2 a b*⟪e,e⟫ := by rw [eq,mul_one]
      _ = _ := by simp only [dot_xy,det2];ring
  obtain ⟨a,b⟩ := opposed_fan hd fan
  have eq := unit_lagrange hg he
  have q := same_sector ax a (by linarith only [unit_lagrange hu he])
    (by linarith only [eq]) (y:=det2 e g) fx
  have r := same_sector bx (b:= -det2 e v) (by rw [← det_flip v e];exact b)
    (by rw [neg_sq];linarith only [unit_lagrange hv he])
    (y:= -det2 e g) (by rw [neg_sq];linarith only [eq]) fx
  rw [fan_iff hd,dnegR,dnegL,formula u g,formula g v]
  constructor <;> linarith only [q,r]

namespace Chart
variable {C : Chart} {R : Layout} {a b : Plane}
theorem support_estimate (_row : LRow R)
    (ax : |C.Xc a| ≤ R.R.H) (bx : |C.Xc b| ≤ R.R.H)
    (ay : C.Yc a ≤ -R.R.T) (by' : R.R.T ≤ C.Yc b) (X : Plane) (r : ℝ)
    (ha : C.ρ-⟪a,X⟫ ≤ r) (hb : C.ρ-⟪b,X⟫ ≤ r) :
    C.ρ+R.R.T*|C.Yc X|-R.R.H*|C.Xc X| ≤ r := by
  have aux (z : Plane) (h : |C.Xc z| ≤ R.R.H) : C.Xc z*C.Xc X ≤ R.R.H*|C.Xc X| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [C.dot] at ha hb
  rcases le_total (C.Yc X) 0 with s|s
  · rw [abs_of_nonpos s]
    linarith only [hb,aux b bx,mul_le_mul_of_nonpos_right by' s]
  rw [abs_of_nonneg s]
  linarith only [ha,aux a ax,mul_le_mul_of_nonneg_right ay s]

theorem left_distance {X Z : Plane} (hx : 0 ≤ C.Xc X) (hz : C.Xc Z ≤ 0) :
    |C.Xc Z| ≤ dist X Z ∧ ‖X‖ ≤ dist X Z+|C.Yc Z| := by
  have dsq : dist X Z^2 = (C.Xc X-C.Xc Z)^2 + (C.Yc X-C.Yc Z)^2 := by
    rw [dist_eq_norm,C.norm]
    have a : C.Xc (X-Z) = C.Xc X-C.Xc Z := inner_sub_left _ _ _
    have b : C.Yc (X-Z) = C.Yc X-C.Yc Z := by simp only [Yc,det2,PiLp.sub_apply];ring
    rw [a,b]
  have y : C.Yc X-C.Yc Z ≤ dist X Z ∧ -(C.Yc X-C.Yc Z) ≤ dist X Z := by
    have h : |C.Yc X-C.Yc Z| ≤ dist X Z := by
      apply le_of_sq_le_sq _ dist_nonneg
      rw [sq_abs];linarith only [dsq,sq_nonneg (C.Xc X-C.Xc Z)]
    exact ⟨(le_abs_self _).trans h,(neg_le_abs _).trans h⟩
  constructor
  · rw [abs_of_nonpos hz]
    apply le_of_sq_le_sq _ dist_nonneg
    linarith only [dsq,sq_nonneg (C.Yc X-C.Yc Z),sq_nonneg (C.Xc X),
      mul_nonpos_of_nonneg_of_nonpos hx hz]
  apply le_of_sq_le_sq _ (add_nonneg dist_nonneg (abs_nonneg _))
  rw [C.norm,add_sq,sq_abs]
  have k : (C.Yc X-C.Yc Z)*C.Yc Z ≤ dist X Z*|C.Yc Z| := by
    rcases le_total (C.Yc Z) 0 with h|h
    · rw [abs_of_nonpos h];linarith only [mul_le_mul_of_nonpos_right y.2 h]
    rw [abs_of_nonneg h];exact mul_le_mul_of_nonneg_right y.1 h
  linarith only [dsq,k,mul_nonpos_of_nonneg_of_nonpos hx hz,sq_nonneg (C.Xc Z)]

theorem rate_L {X : ι → Plane} {f : Plane → ℝ} (row : LRow R) (E : Envelope X r f)
    (sup : ∀ i, C.ρ+R.R.T*|C.Yc (X i)|-R.R.H*|C.Xc (X i)| ≤ r i)
    (rate : ∀ i, r i < ‖X i‖ → R.R.H*‖X i‖ ≤ C.Xc (X i) → C.ρ+R.R.L*‖X i‖ ≤ r i)
    (Y : Plane) (side : 0 ≤ C.Xc Y) :
    min ‖Y‖ (C.ρ+R.R.L*‖Y‖) ≤ f Y := by
  obtain ⟨i,eq⟩ := E.cone Y
  have tri := norm_sub_norm_le Y (X i)
  rw [← dist_eq_norm] at tri
  obtain ⟨lp,lh,hh⟩ := row.range
  have hp := lp.trans lh
  obtain ⟨tp,_,lr⟩ := row.safe
  rcases le_or_gt ‖X i‖ (r i) with h|h
  · exact (min_le_left _ _).trans (by linarith only [tri,eq,h])
  apply le_trans (min_le_right _ _)
  rcases le_or_gt (C.Xc (X i)) 0 with neg|pos
  · obtain ⟨a,b⟩ := left_distance side neg
    have lt : R.R.L ≤ R.R.T := by nlinarith only [lr,tp,lp,lh,hh,sq_nonneg R.R.H]
    have c : R.R.L+R.R.H ≤ 1 := by linarith
    linarith only [sup i,eq,mul_le_mul_of_nonneg_left b lp,mul_le_mul_of_nonneg_left a hp,
      mul_le_mul_of_nonneg_right lt (abs_nonneg (C.Yc (X i))),
      mul_le_mul_of_nonneg_right c (dist_nonneg (x:=Y) (y:=X i))]
  have lo : C.ρ+R.R.L*‖X i‖ ≤ r i := by
    rcases le_total (R.R.H*‖X i‖) (C.Xc (X i)) with l|l
    · exact rate i h l
    have y : R.R.T*‖X i‖ ≤ |C.Yc (X i)| := by
      apply le_of_sq_le_sq _ (abs_nonneg _)
      rw [mul_pow,sq_abs]
      linarith only [C.norm (X i),pow_le_pow_left₀ pos.le l 2,
        mul_le_mul_of_nonneg_right row.safe.2.1 (sq_nonneg ‖X i‖)]
    have sa := sup i
    rw [abs_of_pos pos] at sa
    linarith only [sa,mul_le_mul_of_nonneg_right lr (norm_nonneg (X i)),
      mul_le_mul_of_nonneg_left y tp,mul_le_mul_of_nonneg_left l hp]
  linarith only [lo,eq,mul_le_mul_of_nonneg_left tri lp,
    mul_le_mul_of_nonneg_right (show R.R.L ≤ 1 by linarith) (dist_nonneg (x:=Y) (y:=X i))]

#print axioms rate_L
end Chart
#print axioms within_gap
end Piercing.Simplified

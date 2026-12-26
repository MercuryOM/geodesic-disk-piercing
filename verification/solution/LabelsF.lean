import Envelope
import BookF
open scoped RealInnerProductSpace
namespace Piercing.Simplified
namespace Chart
variable {C : Chart} {a b v : Plane} {k : ℝ} {f : Plane → ℝ}

theorem labels_F (hk : 1/4 ≤ k) (kt : k < 1/3)
    (ax : C.Xc a = -k) (bx : C.Xc b = -k) (ay : C.Yc a ≤ -0.9428) (by' : 0.9428 ≤ C.Yc b)
    (sa : ∀ X, C.ρ-⟪a,X⟫ ≤ f X) (sb : ∀ X, C.ρ-⟪b,X⟫ ≤ f X)
    (one : ∀ X, C.ρ ≤ f X) (norm : ∀ X, ‖X‖-C.ρ ≤ f X)
    (hv : ‖v‖ = 1) (vl : 0.956 < C.Xc v) (yl : 0 ≤ C.Yc v) (yh : C.Yc v < 0.292)
    (virt : ∀ X, dist X ((C.ρ*2.093) • v)-C.ρ*2.093 ≤ f X) :
    C.LabelBound bookF f := by
  intro p q x y h
  have right : C.Xc v ≤ 1 := by
    have b := C.norm v
    rw [hv] at b
    nlinarith [sq_nonneg (C.Yc v)]
  have sup (w : ℝ) (hw : w ≤ 1+(1/4)*x+0.9428*|y| ∧ w ≤ 1+(1/3)*x+0.9428*|y|) :
      C.ρ*w ≤ f (C.loc x y) := by
    have h : w ≤ 1+k*x+0.9428*|y| := by
      rcases le_total x 0 with h|h
      · linarith only [hw.2,mul_le_mul_of_nonpos_right kt.le h]
      linarith only [hw.1,mul_le_mul_of_nonneg_right hk h]
    rcases le_total y 0 with y'|y'
    · have lo := sb (C.loc x y)
      rw [loc_dot,bx] at lo
      rw [abs_of_nonpos y'] at h
      have t : w ≤ 1-(-k*x+C.Yc b*y) := by
        linarith only [h,mul_le_mul_of_nonpos_right by' y']
      linarith only [lo,mul_le_mul_of_nonneg_left t C.pos.le]
    have lo := sa (C.loc x y)
    rw [loc_dot,ax] at lo
    rw [abs_of_nonneg y'] at h
    have t : w ≤ 1-(-k*x+C.Yc a*y) := by
      linarith only [h,mul_le_mul_of_nonneg_right ay y']
    linarith only [lo,mul_le_mul_of_nonneg_left t C.pos.le]
  rcases h with h|h|h|h|h|h|h
  · norm_num [bookF,rowF,Profile.support] at h
    apply sup
    constructor <;> linarith only [h.1,h.2,le_abs_self y]
  · norm_num [bookF,rowF,Profile.support] at h
    apply sup
    constructor <;> linarith only [h.1,h.2,neg_le_abs y]
  · exact east norm h
  · apply west (by norm_num : (0:ℝ) < 2.093) hv virt
    norm_num [bookF,rowF,Profile.west] at h ⊢
    rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
    · linarith only [h.2.2.2,mul_le_mul_of_nonpos_right vl.le hx,mul_nonpos_of_nonneg_of_nonpos yl hy]
    · linarith only [h.2.1,mul_le_mul_of_nonpos_right vl.le hx,mul_le_mul_of_nonneg_right yh.le hy]
    · linarith only [h.1,mul_le_mul_of_nonneg_right right hx,mul_nonpos_of_nonneg_of_nonpos yl hy]
    linarith only [h.2.2.1,mul_le_mul_of_nonneg_right right hx,mul_le_mul_of_nonneg_right yh.le hy]
  · exact (mul_le_of_le_one_right C.pos.le h).trans (one _)
  · simp [bookF,rowF] at h
  simp [bookF,rowF] at h

theorem loss_F (_hv : ‖v‖ = 1) (vl : 0.956 < C.Xc v) (yl : 0 ≤ C.Yc v) (yh : C.Yc v < 0.292)
    (norm : ∀ u, ‖u‖-C.ρ ≤ f u)
    (virt : ∀ u, dist u ((C.ρ*2.093) • v)-C.ρ*2.093 ≤ f u) : C.LossBound bookF f := by
  intro u n b t z hu ht ht' hx hy hz d hd
  rcases hz with h|⟨rfl,h⟩
  · have a := norm (d • u)
    rw [h,mul_one]
    rwa [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg hd] at a
  have xp : 0 ≤ X t := div_nonneg (by nlinarith) (by positivity)
  have yp : 0 ≤ Y t := by unfold Y;positivity
  have le : 2.093*(1+⟪u,v⟫) ≤ z := by
    rw [C.dot,hx,hy,h]
    cases b <;> norm_num [bookF,rowF,signedX,signedY,signCoord]
    · linarith only [mul_le_mul_of_nonneg_right vl.le xp,mul_le_mul_of_nonneg_right yh.le yp]
    linarith only [mul_le_mul_of_nonneg_right vl.le xp,mul_nonneg yl yp]
  have lo := real_inner_le_norm u (d • u - (C.ρ*2.093) • v)
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,one_mul,← dist_eq_norm] at lo
  linarith only [lo,virt (d • u),mul_le_mul_of_nonneg_left le C.pos.le]

#print axioms labels_F
#print axioms loss_F
end Chart
end Piercing.Simplified

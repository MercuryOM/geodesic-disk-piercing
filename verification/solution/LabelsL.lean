import Envelope
import RegionL
open Set
open scoped RealInnerProductSpace
namespace Piercing.Simplified
namespace Chart
variable {C : Chart} {R : Layout} {a b : Plane} {f : Plane → ℝ}

theorem labels_L (reg : R.R.tri = false) (ext : R.R.ext = true) (hb : ‖b‖ = 1)
    (strong : R.R.strong = true → C.Xc a ≤ 0 ∧ -0.13 ≤ C.Xc b)
    (pa : 0 < R.R.A) (ph : 0 ≤ R.R.H) (pt : 0 ≤ R.R.T)
    (al : -R.R.H ≤ C.Xc a) (ah : C.Xc a ≤ R.R.H) (ay : C.Yc a ≤ -R.R.T)
    (bl : -R.R.H ≤ C.Xc b) (bh : C.Xc b ≤ R.R.H) (by' : R.R.T ≤ C.Yc b)
    (sa : ∀ X, C.ρ-⟪a,X⟫ ≤ f X) (sb : ∀ X, C.ρ-⟪b,X⟫ ≤ f X)
    (one : ∀ X, C.ρ ≤ f X) (norm : ∀ X, ‖X‖-C.ρ ≤ f X)
    (virt : ∀ X, dist X ((C.ρ*R.R.A) • C.e)-C.ρ*R.R.A ≤ f X)
    (rat : ∀ X, 0 ≤ C.Xc X → min ‖X‖ (C.ρ+R.R.L*‖X‖) ≤ f X) : C.LabelBound R f := by
  intro p q x y h
  have up := sa (C.loc x y)
  have dn := sb (C.loc x y)
  rw [C.loc_dot] at up dn
  have via (u : Plane) (h : C.ρ-C.ρ*(C.Xc u*x+C.Yc u*y) ≤ f (C.loc x y))
      (cmp : len (x-p) (y-q) ≤ 1-(C.Xc u*x+C.Yc u*y)) :
      C.ρ*len (x-p) (y-q) ≤ f (C.loc x y) := by
    linarith only [h,mul_le_mul_of_nonneg_left cmp C.pos.le]
  have base (l : len (x-p) (y-q) ≤ 1) : C.ρ*len (x-p) (y-q) ≤ f (C.loc x y) :=
    (mul_le_of_le_one_right C.pos.le l).trans (one _)
  rcases h with h|h|h|h|h|h|h
  · simp only [Profile.support,reg,Bool.false_eq_true,ite_false,Bool.true_and,ite_true] at h
    rcases le_total y 0 with sy|sy
    · apply base
      rcases le_total x 0 with sx|sx
      · linarith only [h.1,mul_nonpos_of_nonneg_of_nonpos pt sy,mul_nonpos_of_nonneg_of_nonpos ph sx]
      by_cases st : R.R.strong = true
      · rw [ite_eq_left st] at h
        linarith only [h.2,mul_nonpos_of_nonneg_of_nonpos pt sy]
      rw [ite_eq_right st] at h
      linarith only [h.2,mul_nonpos_of_nonneg_of_nonpos pt sy,mul_nonneg ph sx]
    apply via a up
    rcases le_total x 0 with sx|sx
    · linarith only [h.1,mul_le_mul_of_nonpos_right al sx,mul_le_mul_of_nonneg_right ay sy]
    by_cases st : R.R.strong = true
    · rw [ite_eq_left st] at h
      linarith only [h.2,mul_nonpos_of_nonpos_of_nonneg (strong st).1 sx,mul_le_mul_of_nonneg_right ay sy]
    rw [ite_eq_right st] at h
    linarith only [h.2,mul_le_mul_of_nonneg_right ah sx,mul_le_mul_of_nonneg_right ay sy]
  · simp only [Profile.support,reg,Bool.false_eq_true,ite_false,Bool.false_and] at h
    rcases le_total y 0 with sy|sy
    · apply via b dn
      rcases le_total x 0 with sx|sx
      · linarith only [h.1,mul_le_mul_of_nonpos_right bl sx,mul_le_mul_of_nonpos_right by' sy]
      linarith only [h.2,mul_le_mul_of_nonneg_right bh sx,mul_le_mul_of_nonpos_right by' sy]
    apply base
    rcases le_total x 0 with sx|sx
    · linarith only [h.1,mul_nonneg pt sy,mul_nonpos_of_nonneg_of_nonpos ph sx]
    linarith only [h.2,mul_nonneg pt sy,mul_nonneg ph sx]
  · exact east norm h
  · apply west pa C.unit virt
    have a0 : C.Xc C.e = 1 := by rw [Xc,real_inner_self_eq_norm_sq,C.unit];norm_num
    have b0 : C.Yc C.e = 0 := by simp [Yc]
    rw [a0,b0,sub_zero]
    exact h.1
  · exact base h
  · obtain ⟨_,st,sx,sy,h₁,h₂⟩ := h
    apply via b dn
    rcases le_or_gt 0 (C.Xc b) with l|l
    · linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos l sx,mul_le_mul_of_nonpos_right by' sy]
    have low := (strong st).2
    have h3 := C.norm b
    rw [hb] at h3
    have ty : 0.991 ≤ C.Yc b := by nlinarith only [h3,low,l,pt,by']
    linarith only [h₂,mul_le_mul_of_nonpos_right low sx,mul_le_mul_of_nonpos_right ty sy]
  have xp : 0 ≤ x := h.2.1.resolve_left (by simp [ext])
  have xo : 0 ≤ C.Xc (C.loc x y) := by
    change 0 ≤ ⟪C.ρ • C.chart x y,C.e⟫
    rw [real_inner_smul_left]
    exact mul_nonneg C.pos.le (xp.trans_eq (C.coord x y).1.symm)
  have lo := rat (C.loc x y) xo
  rw [loc_norm] at lo
  apply le_trans _ lo
  exact le_min (mul_le_mul_of_nonneg_left (le_min_iff.mp h.2.2).1 C.pos.le)
    (by linarith only [mul_le_mul_of_nonneg_left (le_min_iff.mp h.2.2).2 C.pos.le])

#print axioms labels_L
end Chart
end Piercing.Simplified

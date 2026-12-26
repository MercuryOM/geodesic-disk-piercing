import CutExterior
import Vector
import Routes
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
open Piercing.Right
variable {P : Set Plane} {o m v j u : Plane} {σ B ρ k : ℝ}

def frontSet (P : Set Plane) (o m v : Plane) (σ B ρ : ℝ) :=
  {p : Plane | CutRay P o (unitDir o p) (dist o p) ∧ B < dist o p ∧ dist o p < 4*ρ ∧
     0 < σ*det2 v (p-o) ∧ 0 ≤ X m (p-o)}

structure Frame (P : Set Plane) (o m v j : Plane) (σ B ρ k : ℝ) : Prop where
  hm : ‖m‖ = 1
  hv : ‖v‖ = 1
  hj : ‖j‖ = 1
  sign : |σ| = 1
  east : X m v = 1-2*k^2
  south : Y m σ v = -(2*k*Real.sqrt (1-k^2))
  cp : 0 < X m j
  side : 0 ≤ σ*det2 v j
  center : -X m j ≤ ⟪v,j⟫
  lim : o+B • j ∈ closure (frontSet P o m v σ B ρ)

theorem Frame.limit (h : Frame P o m v j σ B ρ k) : Prune.Limit P o j B ρ :=
  by
    unfold Prune.Limit
    refine closure_mono ?_ h.lim
    exact fun _ g => ⟨g.1,g.2.1,g.2.2.1⟩

theorem fan_oriented (sg : |σ| = 1) (h : 0 < σ*det2 u v) (a : 0 ≤ σ*det2 u j)
    (b : 0 ≤ σ*det2 j v) : InFan u v j := by
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp sg with l|l
  · rw [l,one_mul] at h a b
    exact (fan_iff h).mpr ⟨a,b⟩
  rw [l,neg_one_mul] at h a b
  apply InFan.swap
  apply (fan_iff (show 0 < det2 v u by rw [det_flip];exact h)).mpr
  rw [det_flip v j,det_flip j u]
  exact ⟨b,a⟩

theorem choose_side (hm : ‖m‖ = 1) (sg : |σ| = 1) (east : 0 < X m v)
    (south : Y m σ v < 0) (bound : -X m u ≤ ⟪v,u⟫)
    (outside : ¬ InFan (-m) v u) : 0 < σ*det2 v u ∧ 0 ≤ X m u := by
  rw [dot hm sg] at bound
  have pos : 0 < σ*det2 (-m) v := by rw [dnegL,mul_neg];exact neg_pos.mpr south
  have left (h : 0 ≤ Y m σ u) : 0 ≤ X m u := by
    by_contra! q
    linarith only [q,bound,mul_neg_of_pos_of_neg east q,mul_nonpos_of_nonpos_of_nonneg south.le h]
  have right (h : Y m σ u < 0) : 0 < σ*det2 v u := by
    by_contra! a
    apply outside
    apply fan_oriented sg pos
    · rw [dnegL,mul_neg];exact (neg_pos.mpr h).le
    rw [det_flip u v,mul_neg];exact neg_nonneg.mpr a
  rw [det hm]
  rcases lt_trichotomy 0 (Y m σ u) with h|h|h
  · have p := left h.le
    exact ⟨sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg south.le p).trans_lt
      (mul_pos east h)),p⟩
  · have p := left h.le
    have z : 0 < X m u := p.lt_of_ne (by
      intro g
      apply outside
      apply fan_oriented sg pos
      · rw [dnegL,mul_neg]; exact neg_nonneg.mpr h.ge
      rw [det hm,← h,← g];simp)
    exact ⟨by rw [← h,mul_zero,zero_sub];exact neg_pos.mpr (mul_neg_of_neg_of_pos south z),p⟩
  have a := right h
  rw [det hm] at a
  exact ⟨a,le_of_not_gt fun q => by
    linarith only [a,mul_neg_of_pos_of_neg east h,mul_pos_of_neg_of_neg south q]⟩

theorem make_frame (ho : o ∈ P) (hm : ‖m‖ = 1) (hv : ‖v‖ = 1) (hj : ‖j‖ = 1)
    (sg : |σ| = 1) (east : X m v = 1-2*k^2)
    (south : Y m σ v = -(2*k*Real.sqrt (1-k^2))) (kp : 0 < k) (kt : k < 1/3)
    (bp : 0 < B) (hs : o+B • j ∈ closure {p : Plane | p ∉ P ∧ B < dist o p ∧
      dist o p < 4*ρ ∧ ¬ InFan (-m) v (p-o) ∧ -X m (p-o) ≤ ⟪v,p-o⟫}) :
    Frame P o m v j σ B ρ k := by
  have xp : 0 < X m v := by nlinarith
  have sn : Y m σ v < 0 := by
    rw [south];exact neg_neg_of_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr (by nlinarith)))
  have lim : o+B • j ∈ closure (frontSet P o m v σ B ρ) := by
    refine closure_mono ?_ hs
    rintro p ⟨out,l,h,ex,b⟩
    exact ⟨cut_exterior out ho,l,h,choose_side hm sg xp sn b ex⟩
  have cl : IsClosed {p : Plane | 0 ≤ σ*det2 v (p-o) ∧ 0 ≤ X m (p-o) ∧
      -X m (p-o) ≤ ⟪v,p-o⟫} := by
    unfold X det2
    simp only [ofPred_and]
    exact (isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
  have last := closure_minimal (t:={p : Plane | 0 ≤ σ*det2 v (p-o) ∧ 0 ≤ X m (p-o) ∧
      -X m (p-o) ≤ ⟪v,p-o⟫}) (by
        rintro p ⟨_,_,_,ex,b⟩
        have h := choose_side hm sg xp sn b ex
        exact ⟨h.1.le,h.2,b⟩) cl hs
  change 0 ≤ σ*det2 v (o+B • j-o) ∧ 0 ≤ X m (o+B • j-o) ∧
      -X m (o+B • j-o) ≤ ⟪v,o+B • j-o⟫ at last
  unfold X at last
  rw [add_sub_cancel_left,det_flip v,det_smul_l,det_flip j v,
    real_inner_smul_left,real_inner_smul_right] at last
  have side : 0 ≤ σ*det2 v j := by
    apply nonneg_of_mul_nonneg_right _ bp
    linarith only [last.1]
  have cx : 0 ≤ X m j := nonneg_of_mul_nonneg_right last.2.1 bp
  have bound : -X m j ≤ ⟪v,j⟫ := by
    unfold X
    apply le_of_mul_le_mul_left _ bp
    linarith only [last.2.2]
  refine ⟨hm,hv,hj,sg,east,south,cx.lt_of_ne ?_,side,bound,lim⟩
  intro zero
  have unit := unit_xy hm sg hj
  rw [dot hm sg] at bound
  rw [det hm] at side
  rw [← zero] at unit bound side
  rcases lt_trichotomy 0 (Y m σ j) with g|g|g
  · linarith only [bound,mul_neg_of_neg_of_pos sn g]
  · rw [← g] at unit;norm_num at unit
  linarith only [side,mul_neg_of_pos_of_neg xp g]
end Piercing.Simplified

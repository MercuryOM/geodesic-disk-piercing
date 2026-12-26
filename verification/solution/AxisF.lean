import NarrowF
import SupportPlane
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {P : Set Plane} {o c g u v e : Plane} {F : Plane → Plane}
    {k ρ B r l : ℝ}

theorem axis_test (hp : SimpleRegion P) (ho : o ∈ P) (hc : c ∈ P) (hr : ρ ≤ r)
    (rad : Radial P o F) (ball : closedBall o B ⊆ P) (hρ : 0 < ρ)
    (kp : 0 < k) (kt : k < 1/3) (bd : ρ/k ≤ B)
    (he : ‖e‖ = 1) (hg : ‖g‖ = 1) (dir : F c = d P o c • g)
    (hz : r < d P o c) (cap : d P o c-r ≤ ρ)
    (miss : o+(ρ/k) • e ∉ geoDisk P c r)
    (leq : l = min (d P o c/ρ) (1/k)) :
    1+2*k^2*l*((d P o c-r)/ρ)-k^2*((d P o c-r)/ρ)^2 > 2*k*l*⟪g,e⟫ := by
  let L := ρ*l
  have lm : L = min (d P o c) (ρ/k) := by
    unfold L
    rw [leq,mul_min_of_nonneg _ _ hρ.le,mul_div_cancel₀ _ hρ.ne',mul_one_div]
  have bp := div_pos hρ kp
  have lb : ρ ≤ L := by
    rw [lm]
    exact le_min (hr.trans hz.le) ((le_div_iff₀ kp).mpr (mul_le_of_le_one_right hρ.le (by linarith)))
  have lp := hρ.trans_le lb
  have bl : L ≤ B := lm.trans_le ((min_le_right _ _).trans bd)
  have pre : ∀ a : ℝ, 0 ≤ a → a < L → o+a • g ∈ interior P := by
    intro a ha lt
    apply interior_maximal (ball_subset_closedBall.trans ball) isOpen_ball
    rw [mem_ball,dist_comm,ray_dist o g ha,hg,mul_one]
    exact lt.trans_le bl
  obtain ⟨hm,_,eq⟩ := rad.truncate hp ho hc dir lp (lm.trans_le (min_le_left _ _)) pre
  have pv : dist o (o+(ρ/k) • e) ≤ B := by rw [ray_dist o e bp.le,he,mul_one];exact bd
  have pm : o+(ρ/k) • e ∈ P := ball (by rw [mem_closedBall,dist_comm];exact pv)
  have vis := chord ball (show dist o (o+L • g) ≤ B by rw [ray_dist o g lp.le,hg,mul_one];exact bl) pv
  have mt : r < d P c (o+(ρ/k) • e) := lt_of_not_ge fun h =>
    miss ((disk_iff hp hc (hρ.le.trans hr)).mpr ⟨pm,h⟩)
  have tr := d_triangle hp hc hm pm
  rw [d_symm P c (o+L • g),vis.eq_dist,dist_add_left] at tr
  have cmp : (L-(d P o c-r))^2 < dist (L • g) ((ρ/k) • e)^2 :=
    pow_lt_pow_left₀ (by linarith only [tr,mt,eq]) (by linarith) (by norm_num)
  rw [dist_eq_norm,norm_sub_sq_real,norm_smul,norm_smul,hg,he,mul_one,mul_one,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at cmp
  unfold L at cmp
  field_simp at cmp ⊢
  linarith only [cmp]

theorem axis_projection (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hg : ‖g‖ = 1)
    (hn : u+v ≠ 0) (eq : e = midRay u v) (ek : k = gapK u v) :
    min ⟪u,g⟫ ⟪v,g⟫ = -k*⟪g,e⟫ - Real.sqrt (1-k^2)*|det2 e g| := by
  have he : ‖e‖ = 1 := eq ▸ mid_unit hn
  obtain ⟨a,b⟩ := mid_dot hu hv hn
  rw [← eq,← ek] at a b
  have sum : ⟪u,g⟫ + ⟪v,g⟫ = -(2*k)*⟪g,e⟫ := by
    rw [← inner_add_left,real_inner_comm g (u+v),← real_inner_smul_right]
    have id : -(2*k) • e = u+v := by
      rw [eq,ek,gapK,midRay,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
        neg_smul,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn),neg_neg]
    rw [id]
  have ang := unit_lagrange hg he
  have aux := perpendicular_sq hu he hg
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm g e,show ⟪u,e⟫ = -k by linarith only [a],
    neg_sq] at aux
  have eq1 : 1-⟪g,e⟫^2 = (det2 e g)^2 := by linarith only [ang]
  rw [eq1] at aux
  have abs : |⟪u,g⟫ - -k*⟪g,e⟫| = Real.sqrt (1-k^2)*|det2 e g| := by
    rw [← Real.sqrt_sq_eq_abs,aux,Real.sqrt_mul (by
      have t := unit_lagrange hu he
      rw [show ⟪u,e⟫ = -k by linarith only [a],neg_sq] at t
      linarith only [t,sq_nonneg (det2 e u)]),Real.sqrt_sq_eq_abs]
  rw [← abs]
  rcases le_total ⟪u,g⟫ ⟪v,g⟫ with h|h
  · rw [min_eq_left h,abs_of_nonpos (by linarith only [sum,h])]
    ring
  rw [min_eq_right h,abs_of_nonneg (by linarith only [sum,h])]
  linarith only [sum]

#print axioms axis_test
#print axioms axis_projection
end Piercing.Simplified

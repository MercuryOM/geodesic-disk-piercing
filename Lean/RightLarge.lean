import RightFrame
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}

theorem hit_large (G : Sweep P o a b u (-m) r s F f) (cl : Clearance P o ρ B)
    (hp : 0 < ρ) (hr : 0 ≤ r) (hs : d P o b-s = ρ)
    (hz : 0 < d P o a-r) (zh : d P o a-r ≤ ρ)
    (hm : ‖m‖ = 1) (hσ : |σ| = 1) (hj : ‖j‖ = 1) (lim : Limit P o j B ρ)
    (cp : 0 ≤ X m j) (sp : 0 ≤ Y m σ j)
    (he : ‖e‖ = 1) (hf : InFan u (-m) e)
    (ec : 0 ≤ X m e) (ef : 0 < Y m σ e) (angle : X m e*Y m σ j ≤ Y m σ e*X m j)
    (lp : 0 < l) (lb : l*ρ ≤ B) (scale : R*ρ = B)
    (aim : l*X m e < 1 → Aim R (X m j) (Y m σ j) (l*X m e) (l*Y m σ e))
    (h : Passage P o q e t) (lt : l*ρ < t) (bound : d P a q ≤ r-ρ-X m e*t) :
    o+(l*ρ) • e ∈ geoDisk P a r := by
  by_contra miss
  have b0 := hp.trans cl.strict
  obtain ⟨n,M,g,ng⟩ := large G cl hp hr (mul_pos lp hp) lb h lt ec bound miss
  have size : ‖(l*ρ) • e‖ ≤ B := by
    rw [norm_smul,Real.norm_of_nonneg (mul_pos lp hp).le,he,mul_one];exact lb
  have orig := g.origin G cl b0 size
  rw [real_inner_smul_right] at orig
  have low : l*X m e < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [orig,mul_lt_mul_of_pos_left ng (mul_pos lp hp),zh]
  have a' := aim low
  obtain ⟨uy,ang⟩ := order_ray hm hf ef
  have un := unit_xy hm hσ G.unitU
  have en := unit_xy hm hσ he
  have jn := unit_xy hm hσ hj
  have nn := unit_xy hm hσ g.unit
  have gn := ng
  rw [real_inner_comm e n,dot hm hσ] at gn
  rcases le_or_gt (X m u) (X m j) with up|up
  · have dp : 0 < d P o a := by linarith only [hr,hz]
    have dx : ρ+(d P o a-r) ≤ d P o a*(1-X m u) := by
      have pr := G.radial.project G.region G.base G.right G.left G.unitV G.dirV
      rw [G.dirU,real_inner_smul_right,inner_neg_left,real_inner_comm u m,d_symm P b a] at pr
      unfold X;linarith only [pr,G.meet,hs]
    let z := (d P o a-r)/ρ
    let D := d P o a/ρ
    have ez : z*ρ = d P o a-r := div_mul_cancel₀ _ hp.ne'
    have ed : D*ρ = d P o a := div_mul_cancel₀ _ hp.ne'
    have dd : 0 ≤ D := (div_pos dp hp).le
    have rate : 1+z ≤ D*(1-X m u) := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_right_comm D,ed];linarith only [ez,dx]
    have cmp := a'.front jn cp sp angle en ec ef lp nn gn ang un up dd
      (show 0 < z from div_pos hz hp) ((div_le_one hp).mpr zh) rate
    have eq : min R D*ρ = min B (d P o a) := by rw [min_mul_of_nonneg _ _ hp.le,scale,ed]
    have cost := g.cost G cl b0 size dp
    rw [real_inner_smul_right,real_inner_comm e n,dot hm hσ e n,dot hm hσ n u,← eq] at cost
    linarith only [cost,ez,mul_le_mul_of_nonneg_right cmp hp.le]
  obtain ⟨_,_,_,_,_,upper⟩ := a'
  have n1 : X m n ≤ 1 := by nlinarith only [nn,sq_nonneg (Y m σ n)]
  have y : 0 ≤ Y m σ n := by
    by_contra! l
    linarith only [gn,mul_le_mul_of_nonneg_left n1 ec,mul_neg_of_pos_of_neg ef l]
  have t1 : l*X m e*X m n+l*Y m σ e*Y m σ n < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [real_inner_comm e n,dot hm hσ] at orig
    linarith only [orig,zh]
  have lim' := g.limit G cl b0 size hs hj (between hm hσ G.unitU hj uy cp sp up) lim
  have t0 : 0 < ρ+⟪n,(l*ρ) • e⟫ := by
    rw [real_inner_smul_right];exact add_pos hp (mul_pos (mul_pos lp hp) (ec.trans_lt ng))
  have w := (lt_max_iff.mp lim').resolve_left t0.not_gt
  rw [real_inner_smul_right,real_inner_comm e n,dot hm hσ e n,
    inner_add_left,inner_neg_left,real_inner_comm j m,dot hm hσ n j,← scale] at w
  have m1 := mul_le_mul_of_nonneg_right (upper _ _ nn y t1) hp.le
  unfold X at m1 w
  linarith only [w,m1]

#print axioms hit_large
end Piercing.Right


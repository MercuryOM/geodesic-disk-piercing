import FixUse
import FixPack
import CapRegion
open Set
open scoped RealInnerProductSpace
namespace Piercing.Fix
open Grid (base base_pos)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w z x : Plane} {i j : ι}

set_option maxHeartbeats 1600000 in
theorem angular (h : Hard P C R o ρ B F u v w j x) (lo : 1/4 ≤ gapK u v) :
    Pierces (fun i => geoDisk P (C i) (R i)) P 4 := by
  have hi := h.small
  have ratios := h.ratios lo
  obtain ⟨i,a,l,hp,ha,ea,_,_,_,miss,bounds⟩ := h.disk
  have pos := h.supported.minimum.positive
  have hk : 0 < gapK u v := by linarith
  have k1 : 0 < 1-gapK u v := by linarith
  have angle : 2*gapK u v < (1-gapK u v)*⟪a,midRay u v⟫ := by
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [miss.angle,mul_pos (mul_pos hk (by linarith : 0 < 1+gapK u v)) hp]
  have cut := Cap.cutoff_bounds
  have low (g : ℝ) (hg : g < Grid.hstar P o (C j) (R j) ρ) :
      M*g ≤ Grid.ratio P o (C j) (R j) ρ := by
    rw [Grid.ratio_eq]
    exact mul_le_mul_of_nonneg_left hg.le base_pos.le
  rcases le_or_gt Cap.cutoff (gapK u v) with kw|kn
  · have shape := Cap.wide_shape kw hi
    have gain := (bounds.2 (Cap.cut_angle kw hi)).2.le
    have ht0 : (866025403784:ℝ) ≤ M*(Real.sqrt 3/2) := by
      norm_num [M,base]
      nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have ht1 : M*(Real.sqrt 3/2) ≤ (866025403784:ℝ)+1 := by
      norm_num [M,base]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    have hr : (3860000000000:ℝ) ≤ M*(1/Cap.cutoff) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by linarith : 0 < Cap.cutoff)]
      norm_num [M,base];linarith
    rcases le_or_gt (gapK u v) 0.294 with small|big
    · apply four h shape ha ea hp _ middle_ok
      · exact gain
      have hu : 0.698396 ≤ ⟪a,midRay u v⟫ := by
        apply le_of_mul_le_mul_left _ k1
        linarith
      refine ⟨hk.le,?_,?_,by norm_num,by norm_num [M,base,middle],by positivity,
        ht0,ht1,hr,?_,?_⟩
      · norm_num [middle,M,base];linarith
      · norm_num [middle,M,base];linarith
      · apply le_trans _ (low _ (ratios.2 small))
        norm_num [middle,M,base]
      norm_num [middle,X,M,base];linarith
    apply four h shape ha ea hp _ broad_ok
    · exact gain
    have hu : 0.832861 ≤ ⟪a,midRay u v⟫ := by
      apply le_of_mul_le_mul_left _ k1
      linarith
    refine ⟨hk.le,?_,?_,by norm_num,by norm_num [M,base,broad],by positivity,
      ht0,ht1,hr,?_,?_⟩
    · norm_num [broad,M,base];linarith
    · norm_num [broad,M,base];linarith
    · apply le_trans _ (low _ ratios.1)
      norm_num [broad,M,base]
    norm_num [broad,X,M,base];linarith
  have hmin : gapK u v ≤ 0.294 := by linarith
  obtain ⟨_,angle',gain⟩ := bounds.1 lo hmin
  apply four h (Cap.short_shape lo hi) ha ea hp _ thin_ok
  · simp only [Gain,thin,ite_true]
    linarith only [gain]
  refine ⟨hk.le,?_,?_,by norm_num,by norm_num [thin,M,base],by positivity,?_,?_,
    by norm_num [thin,M,base],?_,?_⟩
  · norm_num [thin,M,base];linarith
  · norm_num [thin,M,base];linarith
  · have ht : 0.852945484776 ≤ Real.sqrt (1-0.522^2) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    norm_num [thin,M,base] at ht ⊢
    linarith only [ht]
  · have ht : Real.sqrt (1-0.522^2) ≤ 0.852945484777 :=
      (Real.sqrt_le_iff).mpr (by norm_num)
    norm_num [thin,M,base] at ht ⊢
    linarith only [ht]
  · apply le_trans _ (low _ (ratios.2 hmin))
    norm_num [thin,M,base]
  norm_num [thin,X,M,base];linarith

#print axioms angular
end Piercing.Fix

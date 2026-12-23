import SixHard
import ProjectionSign
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Notch

theorem wide : Cap.cutoff < gapK (U 0) (U 1) ∧ gapK (U 0) (U 1) < 1/3 := by
  rw [gap_value]
  constructor <;> linarith only [Cap.cutoff_bounds.2]

theorem not_searched (i : I) :
    ¬ (0.65 ≤ ⟪U i,midRay (U 0) (U 1)⟫ ∧ ⟪U i,midRay (U 0) (U 1)⟫ ≤ 0.88) := by
  have e : midRay (U 0) (U 1) = pt 1 0 := by
    have h := gap_value
    unfold gapK at h
    have n : ‖U 0+U 1‖ = 14/25 := by linarith
    rw [midRay,n]
    apply PiLp.ext
    intro j
    rw [PiLp.smul_apply,smul_eq_mul,PiLp.neg_apply,PiLp.add_apply]
    fin_cases j <;> norm_num [U,pt]
  rw [e,dot_xy]
  fin_cases i <;> norm_num [U,pt]

/-- A full instance of the wide branch refutes the printed all-target inequality.
The two piercing sites rule out any interpretation as a counterexample to four. -/
theorem counterexample :
    SimpleRegion P ∧ (∀ i, C i ∈ P) ∧ (∀ i, 0 ≤ R i) ∧
    meetAll (fun i => geoDisk P (C i) (R i)) ∧
    Pierces (fun i => geoDisk P (C i) (R i)) P 2 ∧
    ¬ Pierces (fun i => geoDisk P (C i) (R i)) P 1 ∧
    Cap.cutoff < gapK (U 0) (U 1) ∧
    ∃ F : Plane → Plane,
      Hard P C R 0 100 365 F (U 0) (U 1) (U 2) 5 (U 5) ∧
      ¬ Cap.Printed P C R 0 100 F (U 0) (U 1) ∧
      R 0 + 200 = 100 + d P 0 (C 0)*(Cap.slope (midRay (U 0) (U 1)) (U 0)
        (gapK (U 0) (U 1)) - gapK (U 0) (U 1)*⟪U 0,midRay (U 0) (U 1)⟫) := by
  obtain ⟨F,h,_⟩ := radial_map region origin.mem
  refine ⟨region,centers,fun i => minimum.positive.le.trans (minimum.radii i),
    meet,two,?_,wide.1,F,instance_hard h,Cap.incompatible (support h),?_⟩
  · rintro ⟨p,hp,hh⟩
    apply failed h
    refine ⟨p 0,hp 0,?_⟩
    intro i _ _ _ _ _
    obtain ⟨j,hj⟩ := hh i
    rwa [Subsingleton.elim j 0] at hj
  rw [Cap.coefficient (support h),length]
  norm_num [L,R,rad,len]

#print axioms not_searched
#print axioms counterexample
end Piercing.Notch

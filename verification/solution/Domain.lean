import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic

open Set
open scoped ENNReal
noncomputable section
namespace Piercing
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def pt (x y : ℝ) : Plane := !₂[x, y]

def lengthDist (P : Set Plane) (x y : Plane) : ℝ≥0∞ :=
  ⨅ γ : ℝ → Plane, ⨅ _ : ContinuousOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) P ∧
    γ 0 = x ∧ γ 1 = y, eVariationOn γ (Icc 0 1)

def geoDisk (P : Set Plane) (c : Plane) (r : ℝ) : Set Plane :=
  {x | x ∈ P ∧ lengthDist P c x ≤ ENNReal.ofReal r}

def Pierces {ι : Type*} (D : ι → Set Plane) (P : Set Plane) (n : ℕ) :=
  ∃ f : Fin n → Plane, (∀ j, f j ∈ P) ∧ ∀ i, ∃ j, f j ∈ D i

def meetAll {ι : Type*} (D : ι → Set Plane) := ∀ i j, (D i ∩ D j).Nonempty

theorem length_lower (P : Set Plane) (x y : Plane) :
    edist x y ≤ lengthDist P x y := by
  refine le_iInf fun γ => le_iInf fun h => ?_
  rw [← h.2.2.1, ← h.2.2.2]
  exact eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

def linePt (x y : Plane) (t : ℝ) : Plane := x + t • (y-x)

theorem line_dist (x y : Plane) (a b : ℝ) :
    dist (linePt x y a) (linePt x y b) = dist a b * dist x y := by
  rw [dist_eq_norm, Real.dist_eq, dist_comm x y, dist_eq_norm]
  unfold linePt
  rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]

@[simp] theorem line_zero (x y : Plane) : linePt x y 0 = x := by simp [linePt]
@[simp] theorem line_one (x y : Plane) : linePt x y 1 = y := by simp [linePt]

theorem length_visible {P : Set Plane} {x y : Plane}
    (h : MapsTo (linePt x y) (Icc 0 1) P) :
    lengthDist P x y = edist x y := by
  refine le_antisymm ?_ (length_lower P x y)
  have hc : Continuous (linePt x y) := by unfold linePt; fun_prop
  have hl : LipschitzWith (nnDist x y) (linePt x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [line_dist, coe_nnDist, mul_comm]
  refine iInf_le_of_le (linePt x y) (iInf_le_of_le ⟨hc.continuousOn,h,line_zero x y,line_one x y⟩ ?_)
  have hv := hl.lipschitzOnWith.comp_eVariationOn_le
    (show MapsTo (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) from mapsTo_id _)
  simpa [eVariationOn_id_Icc] using hv

theorem dist_sq (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0)^2 + (x 1 - y 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

end Piercing


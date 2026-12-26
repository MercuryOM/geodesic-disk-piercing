import Realize
import NearSide
import Diagonal
import SmallSide
import SmallRoot
import VerticalSide
import NegativeSide
open Set
open scoped ENNReal
namespace Piercing.Simplified

theorem all_spots : NumericChapter := by
  intro R C S W H V D g
  rcases le_or_gt (R^2) 2 with q|q
  · exact g.tiny q
  rcases lt_or_ge S 0 with sn|sp
  · exact g.negative q.le sn
  rcases le_or_gt R 2 with rh|rh
  · exact g.small_side sp q.le rh
  rcases le_or_gt (R-R*C) (1/2) with d|d
  · exact g.near_axis rh sp d
  rcases le_or_gt (R-R*C) 1.15 with e|e
  · exact g.diagonal sp rh (by linarith) e
  exact g.vertical sp rh e.le

theorem complete_local : LocalChapter := from_numeric all_spots

theorem mixed_upper {ι : Type*} {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin 2)))
    (compact : IsCompact P) (nonempty : (interior P).Nonempty)
    (filled : closure (interior P) = P) (hn : 3 ≤ n)
    (g : Polygon (EuclideanSpace ℝ (Fin 2)) n) (boundary : frontier P = g.boundary ℝ)
    (simple : ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
      g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u)
    (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ)
    (centers : ∀ i, c i ∈ P) (radii : ∀ i, 0 ≤ r i) :
    let δ := fun x y : EuclideanSpace ℝ (Fin 2) =>
      ⨅ γ : ℝ → EuclideanSpace ℝ (Fin 2), ⨅ _ : ContinuousOn γ (Icc 0 1) ∧
        MapsTo γ (Icc 0 1) P ∧ γ 0 = x ∧ γ 1 = y, eVariationOn γ (Icc 0 1)
    (∀ i j, i ≠ j → ∃ p ∈ P, δ (c i) p ≤ ENNReal.ofReal (r i) ∧
      δ (c j) p ≤ ENNReal.ofReal (r j)) →
    ∃ p : Fin 4 → P, ∀ i, ∃ k, δ (c i) (p k) ≤ ENNReal.ofReal (r i) :=
  polygon_from_local complete_local P compact nonempty filled hn g boundary simple c r centers radii

#print axioms all_spots
#print axioms complete_local
#print axioms mixed_upper
end Piercing.Simplified

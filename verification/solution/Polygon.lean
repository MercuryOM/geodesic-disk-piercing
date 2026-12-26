import Domain
import Mathlib.Geometry.Polygon.Basic
open Set
noncomputable section
namespace Piercing

/-- Half-open edges count each vertex once. No convexity or angle restrictions. -/
def SimpleRegion (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧ closure (interior P) = P ∧
  ∃ n : ℕ, 3 ≤ n ∧ ∃ g : Polygon Plane n, frontier P = g.boundary ℝ ∧
    ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
      g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u

end Piercing

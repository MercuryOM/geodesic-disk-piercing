import Mathlib.Geometry.Polygon.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open Set
namespace DCG
abbrev E := EuclideanSpace ℝ (Fin 2)

-- Each vertex is counted at its outgoing edge.
def Region (P : Set E) : Prop :=
  IsClosed P ∧ Bornology.IsBounded P ∧ (interior P).Nonempty ∧ P ⊆ closure (interior P) ∧
  ∃ n : ℕ, 3 ≤ n ∧ ∃ v : Fin n → E,
    (∀ z, z ∈ frontier P ↔ ∃ i, z ∈ segment ℝ (v i) (v (finRotate n i))) ∧
    Function.Injective (fun a : Fin n × ↥(Ico (0 : ℝ) 1) =>
      AffineMap.lineMap (v a.1) (v (finRotate n a.1)) a.2.val)

-- Inductive finite polylines with their Euclidean lengths.
inductive Walk (P : Set E) : E → E → ℝ → Prop
| stop (x : E) (hx : x ∈ P) : Walk P x x 0
| edge {x y z : E} {s : ℝ} (inside : segment ℝ x y ⊆ P)
    (tail : Walk P y z s) : Walk P x z (dist x y + s)

def Ball (P : Set E) (x : E) (r : ℝ) : Set E :=
  {z | ∃ s, Walk P x z s ∧ s ≤ r}

def Bound (k : ℕ) : Prop :=
  ∀ P : Set E, Region P → ∀ m : ℕ, ∀ c : Fin m → P, ∀ r : Fin m → ℝ,
  (∀ i, 0 ≤ r i) →
  (∀ i j, i ≠ j → (Ball P (c i) (r i) ∩ Ball P (c j) (r j)).Nonempty) →
  ∃ S : Finset P, S.card ≤ k ∧ ∀ i, ∃ p ∈ S, p.val ∈ Ball P (c i) (r i)

def Exact : Prop := ∀ k, Bound k ↔ 4 ≤ k
end DCG

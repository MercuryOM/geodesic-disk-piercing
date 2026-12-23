import Result
import Polygon
open Set
namespace Piercing

/-- Arbitrary families. The location and radius requirements apply even to
    a one-element family. No convexity, strict radius or finiteness hypothesis. -/
def Bound (n : ℕ) : Prop :=
  ∀ P : Set Plane, SimpleRegion P →
  ∀ (ι : Type) (c : ι → Plane) (r : ι → ℝ),
  (∀ i, c i ∈ P) → (∀ i, 0 ≤ r i) →
  meetAll (fun i => geoDisk P (c i) (r i)) →
  Pierces (fun i => geoDisk P (c i) (r i)) P n

def ExactFour : Prop := Bound 4 ∧ ∀ n, Bound n → 4 ≤ n

theorem necessary {n : ℕ} (h : Bound n) : 4 ≤ n :=
  (lower16.2.2 n).mp (h square square_simple Idx (fun i => (disks i).center)
    (fun i => (disks i).r) center_mem (fun i => (pos_r i).le) meet_pair)

theorem not_three : ¬ Bound 3 := fun h => (by decide : ¬ 4 ≤ 3) (necessary h)

theorem exact_iff_upper : ExactFour ↔ Bound 4 :=
  ⟨And.left, fun h => ⟨h,fun _ => necessary⟩⟩

/-- The two premises remain to be proved for n = 4. -/
theorem reduce_to_finite (n : ℕ)
    (closed : ∀ P, SimpleRegion P → ∀ c ∈ P, ∀ r : ℝ, 0 ≤ r → IsClosed (geoDisk P c r))
    (finite : ∀ P, SimpleRegion P → ∀ (ι : Type) [Finite ι] (c : ι → Plane) (r : ι → ℝ),
      (∀ i, c i ∈ P) → (∀ i, 0 ≤ r i) →
      meetAll (fun i => geoDisk P (c i) (r i)) →
      Pierces (fun i => geoDisk P (c i) (r i)) P n) : Bound n := by
  intro P hP ι c r hc hr hm
  apply compact_piercing hP.1 _ (fun i => closed P hP _ (hc i) _ (hr i))
  intro s
  exact finite P hP (↥s) (fun i => c i) (fun i => r i)
    (fun i => hc i) (fun i => hr i) (fun i j => hm i j)

#print axioms necessary
#print axioms not_three
#print axioms exact_iff_upper
#print axioms reduce_to_finite
end Piercing

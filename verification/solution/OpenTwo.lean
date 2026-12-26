import CompleteL
import CompleteA
import CompleteF
open Set
open scoped ENNReal
namespace Piercing.Simplified

structure OpenTwo : Prop where
  circle : ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {r : ι → ℝ} {o : Plane} {ρ : ℝ},
    SimpleRegion P → o ∈ P → 0 < ρ → Metric.closedBall o (4*ρ) ⊆ P →
    (∀ i, c i ∈ P) → (∀ i, 0 ≤ r i) → (∀ i j, d P (c i) (c j) ≤ r i + r j) →
    Deep P c r o ρ → ∃ a : ℝ, 5/2*ρ ≤ a ∧ a ≤ 14/5*ρ ∧
    ∃ p : Fin 3 → Plane, (∀ j, dist o (p j) = a) ∧
      ∀ i, r i < d P o (c i) → ∃ j, p j ∈ geoDisk P (c i) (r i)
  candidate : ∀ {ι : Type} [Finite ι] {P c r o ρ B F u v w},
    @Supported ι P c r o ρ B F u v w → 0 < gapK u v → gapK u v < 1/3 →
    B < 4*ρ → B < ρ/gapK u v → LocalSize P c r o ρ B F u v → GapPoint P c r o F u v
theorem OpenTwo.assemble (h : OpenTwo) : Chapters :=
  ⟨fun s hm hn b => complete_A s hm hn b,h.circle,
    fun s fail hk kt bd b => complete_F s fail hk kt bd b,h.candidate,fun s fail kp hk b cut hm kl hi size => complete_L s fail kp hk b cut hm kl hi size⟩

theorem polygon_from_two (ch : OpenTwo) {ι : Type*} {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin 2)))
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
  polygon_reduction ch.assemble P compact nonempty filled hn g boundary simple c r centers radii

#print axioms polygon_from_two
end Piercing.Simplified

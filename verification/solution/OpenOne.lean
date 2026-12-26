import CompleteCircle
open Set
open scoped ENNReal
namespace Piercing.Simplified

def LocalChapter : Prop :=
  ∀ {ι : Type} [Finite ι] {P c r o ρ B F u v w},
    @Supported ι P c r o ρ B F u v w → 0 < gapK u v → gapK u v < 1/3 →
    B < 4*ρ → B < ρ/gapK u v → LocalSize P c r o ρ B F u v → GapPoint P c r o F u v
theorem reduce_local (ch : LocalChapter) : OpenTwo :=
  ⟨fun hp ho pos ball hc hr hm deep => complete_circle hp ho pos ball hc hr hm deep,ch⟩

theorem polygon_from_local (ch : LocalChapter) {ι : Type*} {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin 2)))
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
  polygon_from_two (reduce_local ch) P compact nonempty filled hn g boundary simple c r centers radii

#print axioms polygon_from_local
end Piercing.Simplified

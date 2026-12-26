import Network
import Mathlib.Analysis.LocallyConvex.Separation
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Piercing
variable {P S : Set Plane} {x y v : Plane}

theorem peak (hS : S.Finite)
    (ho : ∃ w ∈ S, w ∉ segment ℝ x y) :
    ∃ v ∈ S, v ≠ x ∧ v ≠ y ∧ ∃ H : Plane →ₗ[ℝ] ℝ, ∀ w ∈ S, w ≠ v → H w < H v := by
  obtain ⟨w,hw,hn⟩ := ho
  have hc : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨L,b,hl,hb⟩ := geometric_hahn_banach_closed_point (convex_segment x y) hc.isClosed hn
  obtain ⟨a,ha,hmax⟩ := hS.exists_maximalFor (fun p => L p) S ⟨w,hw⟩
  have top (u) (hu : u ∈ S) : L u ≤ L a := le_of_not_gt fun h => h.not_ge (hmax hu h.le)
  let T := {u ∈ S | L u = L a}
  have hf : T.Finite := hS.subset fun _ h => h.1
  obtain ⟨p,⟨hp,ep⟩,hm⟩ := hf.exists_maximalFor (fun u => ‖u‖^2) T ⟨a,ha,rfl⟩
  have hlt (q) (hq : q ∈ segment ℝ x y) : p ≠ q :=
    fun e => by have h1 := hl _ hq; rw [← e,ep] at h1; exact (h1.trans hb).not_ge (top w hw)
  let M := innerₗ Plane p
  have uniq (u : Plane) (hu : u ∈ T) (hne : u ≠ p) : M u < M p := by
    have h1 : ‖u‖^2 ≤ ‖p‖^2 := le_of_not_gt fun h => h.not_ge (hm hu h.le)
    have h2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    rw [norm_sub_sq_real] at h2
    change ⟪p,u⟫ < ⟪p,p⟫
    rw [real_inner_self_eq_norm_sq]
    linarith
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u ∈ S, u ≠ p → L u + t*M u < L p + t*M p := by
    rw [hS.eventually_all]
    intro u hu
    by_cases h : L u = L a
    · filter_upwards [self_mem_nhdsWithin] with t ht hn'
      rw [h,ep]
      exact add_lt_add_right (mul_lt_mul_of_pos_left (uniq u ⟨hu,h⟩ hn') ht) _
    have h' : L u < L p := ep.symm ▸ (top u hu).lt_of_ne h
    have ev' : ∀ᶠ t : ℝ in 𝓝 0, L u + t*M u < L p + t*M p :=
      (isOpen_lt (f := fun t : ℝ => L u + t*M u) (g := fun t => L p + t*M p) (by fun_prop) (by fun_prop)).eventually_mem (by simpa using h')
    exact (ev'.filter_mono nhdsWithin_le_nhds).mono fun _ ht _ => ht
  obtain ⟨t,ht⟩ := ev.exists
  exact ⟨p,hp,hlt x (left_mem_segment _ _ _),hlt y (right_mem_segment _ _ _),
    L.toLinearMap + t • M,ht⟩

theorem band_finite (N : Network P S) (x y : Plane) : (band P S x y).Finite :=
  N.finite.subset fun _ h => h.1

theorem close_high (hS : S.Finite) (H : Plane →ₗ[ℝ] ℝ) (hm : ∀ w ∈ S, w ≠ v → H w < H v) :
    ∃ r > 0, ∀ z ∈ Metric.ball v r, ∀ w ∈ S, w ≠ v → H w < H z := by
  have he : ∀ᶠ z in 𝓝 v, ∀ w ∈ S, w ≠ v → H w < H z := by
    rw [hS.eventually_all]
    intro w hw
    by_cases h : w = v
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    exact ((isOpen_lt continuous_const H.continuous_of_finiteDimensional).eventually_mem
      (hm w hw h)).mono fun _ hz _ => hz
  exact Metric.mem_nhds_iff.mp he

#print axioms peak
end Piercing



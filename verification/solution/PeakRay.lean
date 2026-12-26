import Peak
open Set
noncomputable section
namespace Piercing
variable {P : Set Plane} {a b v z : Plane} {H : Plane →ₗ[ℝ] ℝ}

private theorem trivial_kernel {u w : Plane} (hu : H u ≠ 0) (hw : H w = 0)
    (hd : axis u w = 0) : w = 0 := by
  change u 0*w 1 - u 1*w 0 = 0 at hd
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  have e (i : Fin 2) : w i • u = u i • w := by
    apply PiLp.ext
    rw [Fin.forall_fin_two]
    simp only [PiLp.smul_apply,smul_eq_mul]
    revert i
    rw [Fin.forall_fin_two]
    constructor <;> constructor <;> linarith
  suffices h : ∀ i : Fin 2, w i = 0 from ⟨h 0,h 1⟩
  intro i
  have he := congrArg H (e i)
  rw [map_smul,map_smul,hw,smul_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_right hu

def peakFrame (h : H z < H v) : Frame where
  H := H
  K := axis (z-v)
  inj := by
    intro x y e1 e2
    apply sub_eq_zero.mp
    apply trivial_kernel (u := z-v) (H := H)
    · rw [map_sub]; exact sub_ne_zero.mpr h.ne
    · rw [map_sub,e2,sub_self]
    · rw [map_sub,e1,sub_self]

theorem peakFrame_eq (h : H z < H v) : (peakFrame h).K z = (peakFrame h).K v :=
  axis_segment (right_mem_segment ℝ v z)

namespace Frame
variable {A : Frame}

theorem off_axis (hz : z ∉ P) (e : A.K z = A.K v) (hv : A.H z < A.H v)
    (h : Visible P v a) (ha : A.H a < A.H z) : A.K a ≠ A.K v := by
  intro he
  obtain ⟨u,hu,eu⟩ := (convex_segment a v).isPreconnected.intermediate_value
    (left_mem_segment ℝ a v) (right_mem_segment ℝ a v) A.Hcont.continuousOn
    (show A.H z ∈ Icc (A.H a) (A.H v) from ⟨ha.le,hv.le⟩)
  have he' : A.K u = A.K v :=
    (convex_hyperplane A.K.isLinear (A.K v)).segment_subset he rfl hu
  have h' := A.inj (he'.trans e.symm) eu
  exact hz (h' ▸ (visible_iff.mp h.symm) hu)

theorem peak_value (e : A.K z = A.K v) (hv : A.H z < A.H v)
    (h : Visible P v a) (ha : A.K a ≠ A.K v) :
    A.Value P z v a (A.flag a z) := by
  have he : A.above v a z := by
    intro w hw hw'
    obtain ⟨t,_,et⟩ := mem_segment_iff_wbtw.mp hw
    have ht : t = 0 := by
      rw [← et,AffineMap.lineMap_apply_module',map_add,map_smul,map_sub,e,smul_eq_mul] at hw'
      exact (mul_eq_zero.mp (add_eq_right.mp hw')).resolve_right (sub_ne_zero.mpr ha)
    rw [← et,ht,AffineMap.lineMap_apply_zero]
    exact hv
  have h' := A.edge_value z h
  rw [count,ite_eq_left he] at h'
  have f : A.flag v z = 0 := by simp [flag,e]
  rwa [f,sub_zero] at h'

theorem different_flags {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (e : A.K z = A.K v) (ha : A.K a ≠ A.K v) (hb : A.K b ≠ A.K v)
    (h : z ∈ segment ℝ (linePt v a s) (linePt v b t)) :
    A.flag a z ≠ A.flag b z := by
  have l {x : Plane} {u : ℝ} (hu : 0 < u) (hx : A.K x < A.K v) :
      A.K (linePt v x u) < A.K v := by
    rw [linePt,map_add,map_smul,map_sub,smul_eq_mul]
    exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hu (sub_neg.mpr hx))
  have r {x : Plane} {u : ℝ} (hu : 0 < u) (hx : A.K v < A.K x) :
      A.K v < A.K (linePt v x u) := by
    rw [linePt,map_add,map_smul,map_sub,smul_eq_mul]
    exact lt_add_of_pos_right _ (mul_pos hu (sub_pos.mpr hx))
  rcases ha.lt_or_gt with h1|h1 <;> rcases hb.lt_or_gt with h2|h2
  · exact (e.not_lt ((convex_halfSpace_lt A.K.isLinear (A.K v)).segment_subset
      (l hs h1) (l ht h2) h)).elim
  · simp [flag,e,h1.not_gt,h2]
  · simp [flag,e,h1,h2.not_gt]
  · exact (e.not_gt ((convex_halfSpace_gt A.K.isLinear (A.K v)).segment_subset
      (r hs h1) (r ht h2) h)).elim

end Frame
#print axioms Frame.different_flags
#print axioms Frame.peak_value
end Piercing


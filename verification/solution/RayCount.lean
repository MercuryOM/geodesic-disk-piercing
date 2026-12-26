import Outside
open Set Filter
open scoped Topology
noncomputable section
namespace Piercing

structure Frame where
  K : Plane →ₗ[ℝ] ℝ
  H : Plane →ₗ[ℝ] ℝ
  inj : ∀ {x y}, K x = K y → H x = H y → x = y

namespace Frame
variable (A : Frame) {a b z : Plane}

def above (a b z : Plane) : Prop :=
  ∀ w ∈ segment ℝ a b, A.K w = A.K z → A.H z < A.H w

def below (a b z : Plane) : Prop :=
  ∀ w ∈ segment ℝ a b, A.K w = A.K z → A.H w < A.H z

def flag (a z : Plane) : ℤ := if A.K z < A.K a then 1 else 0

open Classical in
def count (a b z : Plane) : ℤ :=
  if A.above a b z then A.flag b z - A.flag a z else 0

def jump (a z w : Plane) : ℤ :=
  if A.H z < A.H a then A.flag a w - A.flag a z else 0

theorem Kcont : Continuous A.K := A.K.continuous_of_finiteDimensional
theorem Hcont : Continuous A.H := A.H.continuous_of_finiteDimensional

theorem above_or_below (hz : z ∉ segment ℝ a b) : A.above a b z ∨ A.below a b z := by
  by_contra! hn
  obtain ⟨u,hu⟩ := hn
  unfold above at u
  unfold below at hu
  push Not at u hu
  obtain ⟨x,hx,kx,ex⟩ := u
  obtain ⟨y,hy,ky,ey⟩ := hu
  have cv := (convex_segment a b).inter (convex_hyperplane A.K.isLinear (A.K z))
  obtain ⟨w,⟨hw,kw⟩,ew⟩ := cv.isPreconnected.intermediate_value
    ⟨hx,kx⟩ ⟨hy,ky⟩ A.Hcont.continuousOn (show A.H z ∈ Icc (A.H x) (A.H y) from ⟨ex,ey⟩)
  exact hz ((A.inj kw ew) ▸ hw)

private theorem tube (a b : Plane) (R : Plane → Plane → Prop)
    (hopen : IsOpen {p : Plane × Plane | R p.1 p.2})
    (h : ∀ w ∈ segment ℝ a b, A.K w = A.K z → R z w) :
    ∀ᶠ y in 𝓝 z, ∀ w ∈ segment ℝ a b, A.K w = A.K y → R y w := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  have ho : IsOpen {p : Plane × Plane | A.K p.2 ≠ A.K p.1 ∨ R p.1 p.2} :=
    (isClosed_eq (A.Kcont.comp continuous_snd) (A.Kcont.comp continuous_fst)).isOpen_compl.union hopen
  obtain ⟨U,V,hu,_,hz,hv,he⟩ := generalized_tube_lemma
    (isCompact_singleton (x := z)) hc ho (by
      rintro ⟨p,q⟩ ⟨hp,hq⟩
      change p = z at hp
      subst p
      exact or_iff_not_imp_left.mpr fun e => h q hq (not_not.mp e))
  filter_upwards [hu.mem_nhds (hz (mem_singleton _))] with y hy w hw e
  exact (he (show (y,w) ∈ U ×ˢ V from ⟨hy,hv hw⟩)).resolve_left (not_not.mpr e)

theorem count_below (h : A.below a b z) : A.count a b z = 0 := by
  unfold count
  split
  · rename_i h'
    have n (w : Plane) (hw : w ∈ segment ℝ a b) : A.K w ≠ A.K z :=
      fun e => (h w hw e).not_ge (h' w hw e).le
    have e : A.K z < A.K a ↔ A.K z < A.K b := by
      constructor
      · intro ha
        by_contra! hb
        obtain ⟨w,hw,ew⟩ := (convex_segment a b).isPreconnected.intermediate_value
          (right_mem_segment ℝ a b) (left_mem_segment ℝ a b) A.Kcont.continuousOn
          (show A.K z ∈ Icc (A.K b) (A.K a) from ⟨hb,ha.le⟩)
        exact n w hw ew
      · intro hb
        by_contra! ha
        obtain ⟨w,hw,ew⟩ := (convex_segment a b).isPreconnected.intermediate_value
          (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) A.Kcont.continuousOn
          (show A.K z ∈ Icc (A.K a) (A.K b) from ⟨ha,hb.le⟩)
        exact n w hw ew
    simp [flag,e]
  · rfl

private theorem flag_stable (e : A.K a ≠ A.K z) :
    ∀ᶠ w in 𝓝 z, A.flag a w = A.flag a z := by
  rcases e.lt_or_gt with e|e
  · filter_upwards [(isOpen_lt continuous_const A.Kcont).mem_nhds e] with w hw
    change A.K a < A.K w at hw
    simp [flag,hw.not_gt,e.not_gt]
  filter_upwards [(isOpen_lt A.Kcont continuous_const).mem_nhds e] with w hw
  change A.K w < A.K a at hw
  simp [flag,hw,e]

private theorem jump_hi (h : A.K a = A.K z → A.H z < A.H a) :
    ∀ᶠ w in 𝓝 z, A.jump a z w = A.flag a w - A.flag a z := by
  by_cases e : A.H z < A.H a
  · exact Eventually.of_forall fun _ => ite_eq_left e
  filter_upwards [A.flag_stable (mt h e)] with w hw
  simp [jump,e,hw]

private theorem jump_lo (h : A.K a = A.K z → A.H a < A.H z) :
    ∀ᶠ w in 𝓝 z, A.jump a z w = 0 := by
  by_cases e : A.H z < A.H a
  · filter_upwards [A.flag_stable (mt h e.not_gt)] with w hw
    simp [jump,e,hw]
  exact Eventually.of_forall fun _ => ite_eq_right e

/-- The endpoint corrections cancel at joined edges, including vertex hits. -/
theorem count_local (hz : z ∉ segment ℝ a b) :
    ∀ᶠ w in 𝓝 z, A.count a b w - A.count a b z = A.jump b z w - A.jump a z w := by
  rcases A.above_or_below hz with h|h
  · have ev := A.tube a b (fun y w => A.H y < A.H w)
      (isOpen_lt (A.Hcont.comp continuous_fst) (A.Hcont.comp continuous_snd)) h
    filter_upwards [ev,A.jump_hi (h a (left_mem_segment _ _ _)),
      A.jump_hi (h b (right_mem_segment _ _ _))] with w hw ha hb
    change A.above a b w at hw
    rw [ha,hb,count,count,ite_eq_left h,ite_eq_left hw]
    ring
  have ev := A.tube a b (fun y w => A.H w < A.H y)
    (isOpen_lt (A.Hcont.comp continuous_snd) (A.Hcont.comp continuous_fst)) h
  filter_upwards [ev,A.jump_lo (h a (left_mem_segment _ _ _)),
    A.jump_lo (h b (right_mem_segment _ _ _))] with w hw ha hb
  rw [ha,hb,A.count_below h,A.count_below hw,sub_zero]

end Frame
#print axioms Frame.count_local
end Piercing


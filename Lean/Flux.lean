import RayCount
open Set Filter
open scoped Topology
namespace Piercing
namespace Frame

variable (A : Frame) {P : Set Plane} {z a b c : Plane} {i j : ℤ}

def High (P : Set Plane) (w : Plane) := ∀ p ∈ P, A.H p < A.H w

/-- A crossing number at z, with a witness defined at every exterior point. -/
def Value (P : Set Plane) (z a b : Plane) (i : ℤ) : Prop :=
  ∃ f : Plane → ℤ, f z = i ∧ (∀ w, A.High P w → f w = 0) ∧
    ∀ y ∈ Pᶜ, ∀ᶠ w in 𝓝 y, f w - f y = A.jump b y w - A.jump a y w

theorem edge_value (z : Plane) (h : Visible P a b) :
    A.Value P z a b (A.count a b z) := by
  refine ⟨A.count a b,rfl,fun w hw => A.count_below (fun q hq _ => hw q ((visible_iff.mp h) hq)),?_⟩
  exact fun y hy => A.count_local fun e => hy ((visible_iff.mp h) e)

theorem low_value (h : Visible P a b) (ha : A.H a < A.H z) (hb : A.H b < A.H z) :
    A.Value P z a b 0 := by
  have e : A.below a b z := fun _ hw _ =>
    (convex_halfSpace_lt A.H.isLinear (A.H z)).segment_subset ha hb hw
  rw [← A.count_below e]
  exact A.edge_value z h

variable {A}
theorem Value.add (a1 : A.Value P z a b i) (a2 : A.Value P z b c j) :
    A.Value P z a c (i+j) := by
  obtain ⟨f,rfl,hf,h1⟩ := a1
  obtain ⟨g,rfl,hg,h2⟩ := a2
  refine ⟨fun w => f w + g w,rfl,fun w hw => by simp [hf w hw,hg w hw],?_⟩
  intro y hy
  filter_upwards [h1 y hy,h2 y hy] with w hw hw'
  omega

theorem Value.reverse (a1 : A.Value P z a b i) : A.Value P z b a (-i) := by
  obtain ⟨f,rfl,hf,h1⟩ := a1
  refine ⟨fun w => -f w,rfl,fun w hw => by simp [hf w hw],?_⟩
  intro y hy
  filter_upwards [h1 y hy] with w hw
  omega

theorem Value.unique (hp : SimpleRegion P) (hz : z ∉ P)
    (hi : ∃ w, A.High P w) (a1 : A.Value P z a b i) (a2 : A.Value P z a b j) :
    i = j := by
  obtain ⟨f,rfl,hf,h1⟩ := a1
  obtain ⟨g,rfl,hg,h2⟩ := a2
  have hc : ContinuousOn (fun w => f w - g w) Pᶜ := by
    intro y hy
    have he : ∀ᶠ w in 𝓝 y, f w - g w = f y - g y := by
      filter_upwards [h1 y hy,h2 y hy] with w hw hw'
      omega
    exact (continuousAt_const.congr (EventuallyEq.symm he)).continuousWithinAt
  obtain ⟨u,hu⟩ := hi
  have hm : u ∈ Pᶜ := fun e => (lt_irrefl _) (hu _ e)
  have h := (exterior_connected hp).constant hc (show z ∈ Pᶜ from hz) hm
  simpa [hf _ hu,hg _ hu,sub_eq_zero] using h

theorem high_exists (hp : SimpleRegion P) {x y : Plane} (h : A.H x < A.H y) :
    ∃ w, A.High P w := by
  obtain ⟨p,_,hm⟩ := hp.1.exists_isMaxOn (hp.2.1.mono interior_subset) A.Hcont.continuousOn
  refine ⟨p+(y-x),?_⟩
  intro u hu
  rw [map_add,map_sub]
  exact (hm hu).trans_lt (lt_add_of_pos_right _ (sub_pos.mpr h))

end Frame
#print axioms Frame.Value.unique
end Piercing


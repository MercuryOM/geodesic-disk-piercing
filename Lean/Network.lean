import Flux
open Set
namespace Piercing
variable {P S : Set Plane} {x y z u v : Plane}

def way (P : Set Plane) (x y u : Plane) := d P x u + d P u y = d P x y
def band (P S : Set Plane) (x y : Plane) := {u ∈ S | way P x y u}

structure Network (P S : Set Plane) : Prop where
  region : SimpleRegion P
  sub : S ⊆ P
  finite : S.Finite
  next : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ v ∈ S, Step P x y v

theorem network_exists (hp : SimpleRegion P) (hs : S.Finite) (hm : S ⊆ P) :
    ∃ T, S ⊆ T ∧ Network P T := by
  obtain ⟨V,hv⟩ := corners_exist hp
  have h : S ∪ V ⊆ P := union_subset hm (hv.2.1.trans hp.1.isClosed.frontier_subset)
  refine ⟨S ∪ V,subset_union_left,hp,h,hs.union hv.1,?_⟩
  intro x hx y hy hne
  by_cases hxy : Visible P x y
  · exact ⟨y,hy,h hy,hne.symm,hxy,by rw [d_self (h hy),add_zero]⟩
  obtain ⟨v,hm',hn,hw,he⟩ := through_vertex hp hv (h hx) (h hy) hxy
  exact ⟨v,Or.inr hm',h (Or.inr hm'),hn,hw,by rw [hw.eq_dist]; exact he⟩

theorem way.rev (h : way P x y u) : way P y x u := by
  unfold way
  rw [d_symm P y u,d_symm P u x,d_symm P y x,add_comm]
  exact h

theorem way.left (h : way P x y u) (h' : way P x u v) (hp : SimpleRegion P)
    (hx : x ∈ P) (hy : y ∈ P) (hu : u ∈ P) (hv : v ∈ P) :
    way P x y v ∧ way P v y u := by
  unfold way at *
  constructor <;> linarith only [h,h',d_triangle hp hx hv hy,d_triangle hp hv hu hy]

theorem Network.start (N : Network P S) (hx : x ∈ S) (y : Plane) : x ∈ band P S x y :=
  ⟨hx,by unfold way; rw [d_self (N.sub hx),zero_add]⟩

theorem Network.finish (N : Network P S) (hy : y ∈ S) (x : Plane) : y ∈ band P S x y :=
  ⟨hy,by unfold way; rw [d_self (N.sub hy),add_zero]⟩

theorem Network.pos (N : Network P S) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    0 < d P x y := (dist_pos.mpr ne).trans_le (euclidean_le N.region (N.sub hx) (N.sub hy))

/-- Propagate any invariant to the endpoint along shortest visible steps.
    Finiteness is used only for the vertices and the specified sites. -/
theorem Network.follow (N : Network P S) (hx : x ∈ S) (hy : y ∈ S)
    (D : Plane → Prop) (h0 : D x)
    (step : ∀ u ∈ band P S x y, ∀ v ∈ band P S x y, Visible P u v → D u → D v) :
    D y := by
  let T := {u ∈ band P S x y | D u}
  have ht : T.Finite := N.finite.subset fun _ h => h.1.1
  obtain ⟨u,⟨hu,du⟩,hm⟩ := ht.exists_maximalFor (d P x) T ⟨x,N.start hx y,h0⟩
  by_cases e : u = y
  · exact e ▸ du
  obtain ⟨v,hv,h⟩ := N.next u hu.1 y hy e
  have h' : way P y u v := (show way P u y v from h.eq).rev
  obtain ⟨a,b⟩ := hu.2.rev.left h' N.region (N.sub hy) (N.sub hx) (N.sub hu.1) (N.sub hv)
  have hv' : v ∈ band P S x y := ⟨hv,a.rev⟩
  have hlt : d P x u < d P x v := by
    have he := b.rev
    unfold way at he
    linarith only [he,N.pos hu.1 hv h.ne.symm]
  exact (not_le.mpr hlt (hm ⟨hv',step u hu v hv' h.vis du⟩ hlt.le)).elim

theorem same_on_segment (ha : u ∈ segment ℝ x y) (hb : v ∈ segment ℝ x y)
    (he : dist x u = dist x v) : u = v := by
  obtain ⟨a,ha',ea⟩ := mem_segment_iff_wbtw.mp ha
  obtain ⟨b,hb',eb⟩ := mem_segment_iff_wbtw.mp hb
  rw [AffineMap.lineMap_apply_module',add_comm] at ea eb
  change linePt x y a = u at ea
  change linePt x y b = v at eb
  subst u v
  by_cases h : x = y
  · simp [linePt,h]
  have h1 := line_dist x y 0 a
  have h2 := line_dist x y 0 b
  rw [line_zero,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ha'.1] at h1
  rw [line_zero,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg hb'.1] at h2
  rw [h1,h2] at he
  exact congrArg _ (mul_right_cancel₀ (dist_ne_zero.mpr h) he)

theorem Network.off_segment (N : Network P S) (hx : x ∈ S) (hy : y ∈ S)
    (hn : ¬ Visible P x y) : ∃ v ∈ band P S x y, v ∉ segment ℝ x y := by
  by_contra! all
  apply hn
  rw [visible_iff]
  intro z hz
  by_contra h
  have hne : x ≠ z := fun e => h (e ▸ N.sub hx)
  have h' := N.follow hx hy (fun w => dist x w < dist x z) (by simpa using dist_pos.mpr hne)
  have hlt : dist x y < dist x z := by
    apply h'
    intro a ha b hb vis h1
    by_contra! h2
    obtain ⟨w,hw,e⟩ := (convex_segment a b).isPreconnected.intermediate_value
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) (continuous_const.dist continuous_id).continuousOn
      (show dist x z ∈ Icc (dist x a) (dist x b) from ⟨h1.le,h2⟩)
    have ew := same_on_segment ((convex_segment x y).segment_subset (all _ ha) (all _ hb) hw) hz e
    exact h (ew ▸ (visible_iff.mp vis) hw)
  have e := dist_add_dist_eq_iff.mpr (mem_segment_iff_wbtw.mp hz)
  linarith [dist_nonneg (x := z) (y := y)]

#print axioms Network.follow
#print axioms Network.off_segment
end Piercing

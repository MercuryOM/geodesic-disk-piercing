import PeakRay
open Set
namespace Piercing
variable {P S : Set Plane} {x y z v a : Plane} {A : Frame}

theorem Network.low (N : Network P S) (hx : x ∈ S) (hy : y ∈ S)
    (hl : ∀ w ∈ band P S x y, A.H w < A.H z) : A.Value P z x y 0 := by
  apply N.follow hx hy (fun b => A.Value P z x b 0)
  · exact ⟨fun _ => 0,rfl,fun _ _ => rfl,fun _ _ => Filter.Eventually.of_forall fun _ => by simp⟩
  intro a ha b hb vis h
  simpa using h.add (A.low_value vis (hl _ ha) (hl _ hb))

theorem Network.low_prefix (N : Network P S) (hx : x ∈ S) (hy : y ∈ S)
    (ha : a ∈ band P S x y) (hn : ¬ way P x a v)
    (hl : ∀ w ∈ band P S x y, w ≠ v → A.H w < A.H z) : A.Value P z x a 0 := by
  apply N.low hx ha.1
  intro w hw
  have h' := (ha.2.left hw.2 N.region (N.sub hx) (N.sub hy) (N.sub ha.1) (N.sub hw.1)).1
  exact hl w ⟨hw.1,h'⟩ (fun e => hn (e ▸ hw.2))

theorem Network.peak_branch (N : Network P S) (hx : x ∈ S) (hy : y ∈ S)
    (hv : v ∈ band P S x y) (ha : a ∈ S) (h : Step P v x a)
    (hl : ∀ w ∈ band P S x y, w ≠ v → A.H w < A.H z)
    (hz : z ∉ P) (he : A.K z = A.K v) (hh : A.H z < A.H v) :
    A.K a ≠ A.K v ∧ A.Value P z v x (A.flag a z) := by
  have hax := (show way P v x a from h.eq).rev
  have ha' : a ∈ band P S x y :=
    ⟨ha,(hv.2.left hax N.region (N.sub hx) (N.sub hy) (N.sub hv.1) (N.sub ha)).1⟩
  have hn : ¬ way P x a v := by
    intro e
    unfold way at e hax
    linarith [N.pos ha hv.1 h.ne,N.pos hv.1 ha h.ne.symm]
  have hlo := N.low_prefix hx hy ha' hn hl
  have hne := Frame.off_axis hz he hh h.vis (hl a ha' h.ne)
  refine ⟨hne,?_⟩
  simpa using (Frame.peak_value he hh h.vis hne).add hlo.reverse

#print axioms Network.peak_branch
end Piercing

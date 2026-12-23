import Fork
import LowWalk
import PeakGap
open Set
namespace Piercing
variable {P S : Set Plane} {x y : Plane}


theorem Network.no_fork (N : Network P S) : ¬ Fork P S x y := by
  intro h0
  obtain ⟨l,r,h,hm⟩ := minimal_fork N h0
  have hl := h.1
  have hr := h.2.1
  obtain ⟨v,hv,hvl,hvr,H,high⟩ := peak (band_finite N l r)
    (N.off_segment hl hr (h.not_visible N))
  obtain ⟨p,hp,hn⟩ := bypass N h hm hv hvl hvr
  obtain ⟨a,ha,hA⟩ := N.next v hv.1 l hl hvl
  obtain ⟨b,hb,hB⟩ := N.next v hv.1 r hr hvr
  have hvl' := N.sub hv.1
  have hla := (show way P v l a from hA.eq).rev
  have hrb := (show way P v r b from hB.eq).rev
  have ha' : a ∈ band P S l r :=
    ⟨ha,(hv.2.left hla N.region (N.sub hl) (N.sub hr) hvl' (N.sub ha)).1⟩
  have hb' : b ∈ band P S l r :=
    ⟨hb,(hv.2.rev.left hrb N.region (N.sub hr) (N.sub hl) hvl' (N.sub hb)).1.rev⟩
  obtain ⟨z,hz,hzv,low,s,t,hs,ht,hst⟩ := peak_gap N.region (N.sub hl) (N.sub hr) hvl'
    hv.2 hA hB (band_finite N l r) (high a ha' hA.ne) (high b hb' hB.ne) high
  let A := peakFrame hzv
  have eq : A.K z = A.K v := peakFrame_eq hzv
  have ht' : A.H z < A.H v := hzv
  have hlow : ∀ w ∈ band P S l r, w ≠ v → A.H w < A.H z := low
  have hlow' : ∀ w ∈ band P S r l, w ≠ v → A.H w < A.H z :=
    fun w hw => hlow w ⟨hw.1,hw.2.rev⟩
  obtain ⟨ka,va⟩ := N.peak_branch hl hr hv ha hA hlow hz eq ht'
  obtain ⟨kb,vb⟩ := N.peak_branch hr hl ⟨hv.1,hv.2.rev⟩ hb hB hlow' hz eq ht'
  have dl := N.low_prefix hl hr hp hn.1 hlow
  have dr := N.low_prefix hr hl ⟨hp.1,hp.2.rev⟩ hn.2 hlow'
  have e := Frame.Value.unique N.region hz (Frame.high_exists N.region ht')
    (va.add dl) (vb.add dr)
  exact Frame.different_flags hs ht eq ka kb hst (by simpa using e)

/-- Every shortest path from x to y has the same point at each distance.
    The finite network is chosen after quantifying over arbitrary real sites. -/
theorem unique_at (hp : SimpleRegion P) (hx : x ∈ P) : UniqueAt P x := by
  intro y hy p h1 q h2 ep eq ed
  by_contra hn
  let U : Set Plane := {x,y,p,q}
  have hf : U.Finite := by unfold U; exact (((finite_singleton q).insert p).insert y).insert x
  have hu : U ⊆ P := by
    intro u h
    simp only [U,mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨T,sub,N⟩ := network_exists hp hf hu
  exact N.no_fork (x := x) (y := y) ⟨sub (by simp [U]),sub (by simp [U]),
    p,⟨sub (by simp [U]),ep⟩,q,⟨sub (by simp [U]),eq⟩,ed,hn⟩

theorem geodesics_agree (hp : SimpleRegion P) (hx : x ∈ P)
    {f g : ℝ → Plane} (hf : Geodesic P x y f) (hg : Geodesic P x y g) :
    EqOn f g timeSet := by
  intro t ht
  have h1 := hf.split start_mem ht end_mem ht.1 ht.2
  have h2 := hg.split start_mem ht end_mem ht.1 ht.2
  have hy := hf.inside end_mem
  rw [hf.start,hf.finish] at h1
  rw [hf.finish] at hy
  rw [hg.start,hg.finish] at h2
  exact unique_at hp hx y hy _ (hf.inside ht) _ (hg.inside ht) h1 h2
    ((hf.from_start ht).trans (hg.from_start ht).symm)

#print axioms Network.no_fork
#print axioms unique_at
#print axioms geodesics_agree
end Piercing

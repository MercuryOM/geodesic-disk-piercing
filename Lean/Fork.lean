import Peak
open Set
namespace Piercing
variable {P S : Set Plane} {x y v p q : Plane}

def Fork (P S : Set Plane) (x y : Plane) :=
  x ∈ S ∧ y ∈ S ∧ ∃ p ∈ band P S x y, ∃ q ∈ band P S x y,
    d P x p = d P x q ∧ p ≠ q

def Avoids (P : Set Plane) (x y v p : Plane) :=
  ¬ way P x p v ∧ ¬ way P y p v

theorem Fork.not_visible (h : Fork P S x y) (N : Network P S) : ¬ Visible P x y := by
  obtain ⟨hx,hy,p,⟨hp,ep⟩,q,⟨hq,eq⟩,e,ne⟩ := h
  intro hv
  obtain ⟨a,b,_⟩ := flat_split N.region (N.sub hx) (N.sub hp) (N.sub hy) ep hv.eq_dist
  obtain ⟨c,d',_⟩ := flat_split N.region (N.sub hx) (N.sub hq) (N.sub hy) eq hv.eq_dist
  exact ne (same_on_segment a.mem_segment c.mem_segment (b.symm.trans (e.trans d')))

set_option maxHeartbeats 1200000 in
theorem minimal_fork (N : Network P S) (h : Fork P S x y) :
    ∃ a b, Fork P S a b ∧ ∀ u v, Fork P S u v → d P a b ≤ d P u v := by
  let T := {p : Plane × Plane | Fork P S p.1 p.2}
  have ht : T.Finite := (N.finite.prod N.finite).subset fun _ e => ⟨e.1,e.2.1⟩
  obtain ⟨⟨a,b⟩,ha,hm⟩ := ht.exists_minimalFor (fun p => d P p.1 p.2) T ⟨(x,y),h⟩
  refine ⟨a,b,ha,?_⟩
  intro u v e
  have h' : (u,v) ∈ T := e
  exact le_of_not_gt fun hlt => hlt.not_ge (hm h' hlt.le)

theorem comparable (N : Network P S) (hx : x ∈ S) (hy : y ∈ S)
    (hv : v ∈ band P S x y) (hp : p ∈ band P S x y)
    (h : d P x p ≤ d P x v) (hn : ¬ Avoids P x y v p) : way P x v p := by
  by_cases h1 : way P x p v
  · have e : v = p := by
      by_contra ne
      unfold way at h1
      linarith [N.pos hv.1 hp.1 ne]
    rw [e]
    exact (N.finish hp.1 x).2
  have h2 : way P y p v := by_contra fun a => hn ⟨h1,a⟩
  exact (hp.2.rev.left h2 N.region (N.sub hy) (N.sub hx) (N.sub hp.1) (N.sub hv.1)).2.rev

theorem bypass (N : Network P S) (h : Fork P S x y)
    (hm : ∀ u w, Fork P S u w → d P x y ≤ d P u w)
    (hv : v ∈ band P S x y) (hxv : v ≠ x) (hyv : v ≠ y) :
    ∃ p ∈ band P S x y, Avoids P x y v p := by
  obtain ⟨hx,hy,p,hp,q,hq,e,ne⟩ := h
  by_contra! hn
  have ev := hv.2
  have ep := hp.2
  have eq := hq.2
  unfold way at ev ep eq
  rcases le_total (d P x p) (d P x v) with h|h
  · have p' := comparable N hx hy hv hp h (hn p hp)
    have q' := comparable N hx hy hv hq (e ▸ h) (hn q hq)
    have f : Fork P S x v := ⟨hx,hv.1,p,⟨hp.1,p'⟩,q,⟨hq.1,q'⟩,e,ne⟩
    linarith [hm _ _ f,N.pos hv.1 hy hyv]
  · have hv' : v ∈ band P S y x := ⟨hv.1,hv.2.rev⟩
    have h1 : d P y p ≤ d P y v := by rw [d_symm P y p,d_symm P y v]; linarith
    have h2 : d P y p = d P y q := by rw [d_symm P y p,d_symm P y q]; linarith
    have p' := comparable N hy hx hv' (show p ∈ band P S y x from ⟨hp.1,hp.2.rev⟩) h1
      (fun a => hn p hp ⟨a.2,a.1⟩)
    have q' := comparable N hy hx hv' (show q ∈ band P S y x from ⟨hq.1,hq.2.rev⟩)
      (h2 ▸ h1) (fun a => hn q hq ⟨a.2,a.1⟩)
    have f : Fork P S y v := ⟨hy,hv.1,p,⟨hp.1,p'⟩,q,⟨hq.1,q'⟩,h2,ne⟩
    have h3 := hm _ _ f
    rw [d_symm P y v] at h3
    linarith [N.pos hx hv.1 hxv.symm]

#print axioms bypass
end Piercing


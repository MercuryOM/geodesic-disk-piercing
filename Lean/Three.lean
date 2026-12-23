import Escape
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

variable {A : Room} {C E : Target A} {l r L R x y β s t : ℝ}

def AtSite (C E : Target A) (x : ℝ) := site A C.u x ∈ geoDisk A.P E.c E.r

theorem Arc.shift (H : Arc E s t) (e : E.u = rot C.u β)
    (h : -s ≤ x-β) (h' : x-β ≤ t) : AtSite C E x := by
  have m := H.hit h h'
  unfold Hit site at m
  rwa [e,rot_add,add_sub_cancel] at m

theorem Arc.pair (H : Arc E s t) (e : E.u = rot C.u β)
    (h : x ≤ β) (h' : β ≤ y) (le : y-x ≤ s+t) : AtSite C E x ∨ AtSite C E y := by
  obtain ⟨a,b,_,_⟩ := H.bounds
  rcases le_total (-s) (x-β) with hx|hx
  · exact Or.inl (H.shift e hx (by linarith))
  exact Or.inr (H.shift e (by linarith) (by linarith))

theorem periodic (C E : Target A) (x : ℝ) : AtSite C E (x+360) ↔ AtSite C E x := by
  unfold AtSite site
  rw [rot_period]

set_option maxHeartbeats 600000 in
theorem Layout.pierce (H : Layout C l r L R) (h : Meets C E)
    (g : Arc E s t) (hle : l+r ≤ s+t) :
    AtSite C E L ∨ AtSite C E ((L+R)/2) ∨ AtSite C E R := by
  obtain ⟨σ,q,e⟩ := h.against
  let β := σ*(180-q)
  have eq : E.u = rot C.u β := e.eq
  have hβ : -180 ≤ β ∧ β ≤ 180 := by
    unfold β
    rcases e.sign with a|a <;> rw [a] <;> constructor <;> linarith [e.pos,e.le]
  obtain ⟨a,b,_,_⟩ := g.bounds
  have h1 := H.left
  have h2 := H.right
  have h3 := H.low
  have h4 := H.high
  rcases le_total β L with lo|lo
  · rcases H.gap with gap|gap
    · have he := g.pair eq (show R-360 ≤ β by linarith [hβ.1]) lo (by linarith)
      have pe := periodic C E (R-360)
      rw [sub_add_cancel] at pe
      exact he.elim (fun k => Or.inr (Or.inr (pe.mpr k))) Or.inl
    left
    rcases e.sign with es|es
    · have hh : 0 ≤ β := by unfold β;rw [es];linarith [e.le]
      exact g.shift eq (by linarith) (by linarith)
    have eb : β = q-180 := by unfold β;rw [es];ring
    rw [es] at e
    exact g.shift eq (by linarith) (by linarith [gap.1 E q e,g.right.lower])
  rcases le_total R β with hi|hi
  · rcases H.gap with gap|gap
    · have he := g.pair eq hi (show β ≤ L+360 by linarith [hβ.2]) (by linarith)
      rw [periodic] at he
      exact he.elim (fun k => Or.inr (Or.inr k)) Or.inl
    right;right
    rcases e.sign with es|es
    · have eb : β = 180-q := by unfold β;rw [es];ring
      rw [es] at e
      exact g.shift eq (by linarith [gap.2 E q e,g.left.lower]) (by linarith)
    have hh : β ≤ 0 := by unfold β;rw [es];linarith [e.le]
    exact g.shift eq (by linarith) (by linarith)
  rcases le_total β ((L+R)/2) with h'|h'
  · exact (g.pair eq lo h' (by linarith [H.span])).imp id Or.inl
  exact Or.inr (g.pair eq h' hi (by linarith [H.span]))

theorem three_sites {ι : Type} [Finite ι] [Nonempty ι] (T : ι → Target A)
    (h : ∀ i j, Meets (T i) (T j)) :
    ∃ (u : Plane) (L M R : ℝ), ‖u‖ = 1 ∧ ∀ i, site A u L ∈ geoDisk A.P (T i).c (T i).r ∨
      site A u M ∈ geoDisk A.P (T i).c (T i).r ∨ site A u R ∈ geoDisk A.P (T i).c (T i).r := by
  have arc (i : ι) : ∃ l r, Arc (T i) l r := by
    obtain ⟨l,hl⟩ := exists_extent (T i) (show SignOK (-1) from Or.inr rfl)
    obtain ⟨r,hr⟩ := exists_extent (T i) (show SignOK 1 from Or.inl rfl)
    exact ⟨l,r,hl,hr⟩
  choose l r g using arc
  obtain ⟨i,_,hm⟩ := (finite_univ (α := ι)).exists_minimalFor (fun i => l i + r i) univ univ_nonempty
  obtain ⟨a,b,hb⟩ := (g i).layout
  exact ⟨(T i).u,a,(a+b)/2,b,(T i).hu,fun j =>
    hb.pierce (h i j) (g j) (le_of_not_gt fun hh => hh.not_ge (hm (mem_univ j) hh.le))⟩

end Piercing.Inside

import ArcLevel
open Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Inside
variable {A : Room} {C E : Target A} {β x y r m l b L U : ℝ}

def AtSite (C E : Target A) (r x : ℝ) := place A r C.u x ∈ geoDisk A.P E.c E.r
theorem Arc.shift (h : Arc E r l b) (e : E.u = rot C.u β)
    (hx : -l ≤ x-β) (hy : x-β ≤ b) : AtSite C E r x := by
  have a := h.hit _ hx hy
  unfold Hit place at a
  rwa [e,rot_add,add_sub_cancel] at a

theorem Arc.pair (h : Arc E r l b) (e : E.u = rot C.u β)
    (lo : x ≤ β) (hi : β ≤ y) (span : y-x ≤ l+b) :
    AtSite C E r x ∨ AtSite C E r y := by
  rcases le_total (-l) (x-β) with a|a
  · exact .inl (h.shift e a (by linarith [h.right]))
  exact .inr (h.shift e (by linarith [h.left]) (by linarith))

def Three (C E : Target A) (r L U : ℝ) :=
  AtSite C E r (-L) ∨ AtSite C E r ((U-L)/2) ∨ AtSite C E r U

theorem triangle_hits (h : Meets C E) (g : Arc E r l b) (enough : 120 ≤ l+b) :
    Three C E r 120 120 := by
  obtain ⟨σ,q,a⟩ := h.against
  let β := σ*(180-q)
  have e : E.u = rot C.u β := a.eq
  have range : -180 ≤ β ∧ β ≤ 180 := by
    unfold β;rcases a.sign with f|f <;> rw [f] <;> constructor <;> linarith [a.pos,a.le]
  have period (x : ℝ) : AtSite C E r (x+360) ↔ AtSite C E r x := by
    unfold AtSite place;rw [rot_period]
  rcases le_total β (-120) with left|left
  · have t := g.pair e (show 120-360 ≤ β by linarith [range.1]) left (by linarith)
    have a := period (120-360)
    rw [sub_add_cancel] at a
    exact t.elim (fun u => .inr (.inr (a.mpr u))) Or.inl
  rcases le_total β 120 with right|right
  · rcases le_total β ((120-120)/2) with m|m
    · exact (g.pair e left m (by linarith)).imp id Or.inl
    exact .inr (g.pair e m right (by linarith))
  have t := g.pair e right (show β ≤ -120+360 by linarith [range.2]) (by linarith)
  rw [period] at t
  exact t.elim (fun u => .inr (.inr u)) Or.inl

theorem triple_hits (level : Level r m) (h : Meets C E) (g : Arc E r l b)
    (span : (U+L)/2 ≤ l+b) (lp : 0 ≤ L) (up : 0 ≤ U)
    (outer : ∀ σ q, Against C E σ q → 180 ≤ q+width E r (-σ)+
      (if σ=1 then U else L)) : Three C E r L U := by
  obtain ⟨σ,q,a⟩ := h.against
  let β := σ*(180-q)
  have e : E.u = rot C.u β := a.eq
  have far := outer σ q a
  have leftmost (lt : β < -L) : AtSite C E r (-L) := by
    apply (natural_arc E level).shift e (by linarith [width_lo E r (-1)])
    unfold β at *
    rcases a.sign with h|h
    · rw [h] at lt;linarith [a.le]
    rw [h] at far ⊢
    norm_num at far
    linarith
  have rightmost (lt : U < β) : AtSite C E r U := by
    apply (natural_arc E level).shift e _ (by linarith [width_lo E r 1])
    unfold β at *
    rcases a.sign with h|h
    · rw [h] at far ⊢
      norm_num at far
      linarith
    rw [h] at lt;linarith [a.le]
  rcases lt_or_ge β (-L) with h1|h1
  · exact .inl (leftmost h1)
  rcases lt_or_ge U β with h2|h2
  · exact .inr (.inr (rightmost h2))
  rcases le_total β ((U-L)/2) with a|a
  · exact (g.pair e h1 a (by linarith)).imp id Or.inl
  exact .inr (g.pair e a h2 (by linarith))

theorem circle_sites {ι : Type} [Finite ι] [Nonempty ι] (T : ι → Target A)
    (meets : ∀ i j, Meets (T i) (T j)) :
    ∃ r m, Level r m ∧ ∃ i L U, ∀ j, Three (T i) (T j) r L U := by
  obtain ⟨m,g⟩ := start_level
  let H := {i | 5/16 < (T i).z}
  by_cases small : ∃ i ∈ H, total (T i) 2.8 ≤ 2*m
  · obtain ⟨k,hk,e⟩ := small
    obtain ⟨i,hi,least⟩ := (Set.toFinite H).exists_minimalFor
      (fun j => total (T j) 2.8) H ⟨k,hk⟩
    have low {j} (hj : j ∈ H) : total (T i) 2.8 ≤ total (T j) 2.8 :=
      le_of_not_gt fun q => q.not_ge (least hj q.le)
    refine ⟨2.8,m,g,i,2*width (T i) 2.8 (-1),2*width (T i) 2.8 1,?_⟩
    intro j
    apply triple_hits g (meets i j) (natural_arc (T j) g) _
      (by linarith only [width_lo (T i) 2.8 (-1)]) (by linarith only [width_lo (T i) 2.8 1])
    · intro σ q a
      have b := outer_first g a hi
      rcases a.sign with h|h <;> rw [h] at b ⊢ <;> norm_num at b ⊢ <;> exact b
    have h : total (T i) 2.8 ≤ total (T j) 2.8 := by
      rcases le_or_gt (T j).z (5/16) with l|l
      · exact (low hk).trans (e.trans (by
          unfold total
          linarith only [light_width g (show SignOK 1 from .inl rfl) l,
            light_width g (show SignOK (-1) from .inr rfl) l]))
      exact low l
    unfold total at h
    linarith only [h]
  have first (i : ι) : Ready (T i) m := by
    rw [Ready,show radAt m=2.8 from g.eq.symm]
    refine ⟨_,_,natural_arc (T i) g,?_⟩
    rcases le_or_gt (T i).z (5/16) with l|l
    · linarith only [light_width g (show SignOK 1 from .inl rfl) l,
        light_width g (show SignOK (-1) from .inr rfl) l]
    exact le_of_not_gt fun h => small ⟨i,l,h.le⟩
  obtain ⟨s,level,good,endpt⟩ := critical T g first
  refine ⟨radAt s,s,level,?_⟩
  rcases endpt with last|⟨i,hz,lim⟩
  · let i := Classical.arbitrary ι
    refine ⟨i,120,120,fun j => ?_⟩
    obtain ⟨l,b,h,le⟩ := good j
    exact triangle_hits (meets i j) h (by linarith only [le,last])
  refine ⟨i,s+width (T i) (radAt s) (-1),s+width (T i) (radAt s) 1,fun j => ?_⟩
  obtain ⟨l,b,h,le⟩ := good j
  unfold total at lim
  refine triple_hits level (meets i j) h (by linarith only [le,lim])
    (by linarith only [width_lo (T i) (radAt s) (-1),level.left])
    (by linarith only [width_lo (T i) (radAt s) 1,level.left]) ?_
  intro σ q a
  have b := outer_varied level a hz
  rcases a.sign with f|f <;> rw [f] at b ⊢ <;> norm_num at b ⊢ <;> exact b

#print axioms circle_sites
end Piercing.Inside

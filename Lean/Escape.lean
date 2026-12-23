import Extent
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

variable {A : Room} {C E G : Target A} {q r l m : ℝ}

def Exclude (C : Target A) (σ m : ℝ) :=
  ∀ (E : Target A) (q : ℝ), Against C E σ q → 245.1-3*m ≤ q+width E.z

theorem Arc.strong (H : Arc C l r) (hs : min l r < 60) :
    Exclude C 1 (min l r) ∨ Exclude C (-1) (min l r) := by
  by_contra! h
  obtain ⟨e1,e2⟩ := h
  unfold Exclude at e1 e2
  push Not at e1 e2
  obtain ⟨D,p,hd,hd'⟩ := e1
  obtain ⟨J,a,hj,hj'⟩ := e2
  have h1 := (width_spec D.hz D.le).1
  have h2 := (width_spec J.hz J.le).1
  obtain ⟨m,hm,he⟩ := exists_between (show min l r <
    min 60 (min ((245.1-p-width D.z)/3) ((245.1-a-width J.z)/3)) from
      lt_min hs (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at he
  obtain ⟨h60,hD1,hJ1⟩ := he
  let t := (60-m)*2/23
  have h0 : 0 ≤ t := by unfold t;linarith
  have hw := (width_spec C.hz C.le).1.trans (le_min H.left.lower H.right.lower)
  have ht : t ≤ C.z := by unfold t;linarith
  have hD : Boost C D 1 p t := ⟨hd,h0,ht,(H.heavy hs).le,by unfold t;linarith⟩
  have hJ : Boost C J (-1) a t := ⟨hj,h0,ht,(H.heavy hs).le,by unfold t;linarith⟩
  have hb := boost_both hD hJ
  rw [show 60-11.5*t=m by unfold t;ring] at hb
  exact hm.not_ge (H.cap hb h60.le)

structure Layout (C : Target A) (l r L R : ℝ) : Prop where
  low : -180 ≤ L
  high : R ≤ 180
  left : L ≤ 0
  right : 0 ≤ R
  span : R-L ≤ 2*(l+r)
  gap : 360-(R-L) ≤ l+r ∨
    (∀ (E : Target A) (q : ℝ), Against C E (-1) q → 180+L ≤ q+width E.z) ∧
    (∀ (E : Target A) (q : ℝ), Against C E 1 q → 180-R ≤ q+width E.z)

theorem Arc.layout (H : Arc C l r) : ∃ L R, Layout C l r L R := by
  rcases le_or_gt 120 (l+r) with h|h
  · exact ⟨-120,120,by norm_num,by norm_num,by norm_num,by norm_num,by linarith,Or.inl (by linarith)⟩
  have hs : min l r < 60 := by linarith [min_le_left l r,min_le_right l r]
  obtain ⟨a,b,_,_⟩ := H.bounds
  have h1 : 48.5 ≤ min l r := le_min a b
  have h2 : max l r ≤ 71.5 := max_le (by linarith) (by linarith)
  have h3 : 48.5 ≤ max l r := a.trans (le_max_left _ _)
  have hb : 3*min l r+max l r ≤ 2*(l+r) := by
    linarith [min_add_max l r,min_le_left l r,min_le_right l r]
  rcases H.strong hs with e|e
  · refine ⟨114.9-max l r-180,180-(245.1-3*min l r),by linarith,by linarith,
      by linarith,by linarith,by linarith,Or.inr ⟨?_,?_⟩⟩
    · intro E q hq; linarith [H.weak hs hq]
    intro E q hq;linarith [e E q hq]
  refine ⟨245.1-3*min l r-180,180-(114.9-max l r),by linarith,by linarith,
    by linarith,by linarith,by linarith,Or.inr ⟨?_,?_⟩⟩
  · intro E q hq; linarith [e E q hq]
  intro E q hq;linarith [H.weak hs hq]

end Piercing.Inside


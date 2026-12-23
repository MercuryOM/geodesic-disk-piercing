import Cone
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

variable {A : Room} {C E G : Target A} {σ q t r x m n : ℝ}

theorem boost_both (h : Boost C E 1 q t) (g : Boost C G (-1) r t) :
    Both C (60-11.5*t) := by
  intro x hx
  obtain ⟨hb,he⟩ := reach_sq h.zero C.hz.le C.le h.upper
  apply via hb h.long (fun _ ha hl => boost_inside h g ha hl)
  · intro l hl
    rcases le_total 0 x with a|a
    · have hh := h.segment a (by linarith [le_abs_self x,h.zero] : x ≤ 60) l hl
      rwa [one_mul] at hh
    have hh := g.segment (neg_nonneg.mpr a)
      (show -x ≤ 60 by linarith [neg_le_abs x,h.zero]) l hl
    rwa [neg_one_mul,neg_neg] at hh
  have hh := co_small hx (by linarith [h.zero])
  exact he.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hh (by norm_num)) le_rfl) (by linarith))

def Side (C : Target A) (σ r : ℝ) := ∀ x : ℝ, 0 ≤ x → x ≤ r → Hit C (σ*x)

structure Extent (C : Target A) (σ r : ℝ) : Prop where
  lower : width C.z ≤ r
  upper : r ≤ 120
  hits : Side C σ r
  max : ∀ l, width C.z ≤ l → l ≤ 120 → Side C σ l → l ≤ r

theorem exists_extent (C : Target A) (hs : SignOK σ) : ∃ r, Extent C σ r := by
  let W := width C.z
  let D := geoDisk A.P C.c C.r
  let T := Icc W 120 ∩ ⋂ p ∈ Icc (0:ℝ) 120,
    (fun r : ℝ => site A C.u (σ*min p r)) ⁻¹' D
  have cl : IsClosed D := (compact_disk A.hp.1 C.c C.hr).isClosed
  have hc : IsCompact T := by
    apply isCompact_Icc.inter_right
    apply isClosed_iInter
    intro p
    apply isClosed_iInter
    intro _
    apply cl.preimage
    unfold site loc rot co si rad
    fun_prop
  obtain ⟨_,hw,hu⟩ := width_spec C.hz C.le
  have mem {l : ℝ} (hl : W ≤ l) (h' : l ≤ 120) (h : Side C σ l) : l ∈ T := by
    refine ⟨⟨hl,h'⟩,mem_iInter₂.mpr fun p hp => ?_⟩
    exact h _ (le_min hp.1 (by unfold W at hl;linarith)) (min_le_right _ _)
  have h0 : W ∈ T := by
    apply mem le_rfl (by unfold W;linarith)
    intro x hx hx'
    apply C.basic
    unfold W at hx'
    rcases hs with e|e <;> simp [e,abs_of_nonneg hx,hx']
  obtain ⟨a,⟨⟨ha,ha'⟩,hm⟩,ht⟩ := hc.exists_isGreatest ⟨W,h0⟩
  refine ⟨a,ha,ha',?_,fun _ hl h' h => ht (mem hl h' h)⟩
  intro p hp hp'
  have hh : site A C.u (σ*min p a) ∈ D :=
    mem_iInter₂.mp hm p ⟨hp,hp'.trans ha'⟩
  rwa [min_eq_left hp'] at hh

structure Arc (C : Target A) (l r : ℝ) : Prop where
  left : Extent C (-1) l
  right : Extent C 1 r

variable {l : ℝ}
theorem Arc.bounds (H : Arc C l r) : 48.5 ≤ l ∧ 48.5 ≤ r ∧ l ≤ 120 ∧ r ≤ 120 :=
  let w := (width_spec C.hz C.le).2.1
  ⟨w.trans H.left.lower,w.trans H.right.lower,H.left.upper,H.right.upper⟩

theorem Arc.hit (H : Arc C l r) (hl : -l ≤ x) (hr : x ≤ r) : Hit C x := by
  rcases le_total 0 x with h|h
  · simpa using H.right.hits x h hr
  simpa using H.left.hits (-x) (by linarith) (by linarith)

theorem Arc.cap (H : Arc C l r) (h : Both C m) (hm : m ≤ 60) : m ≤ min l r := by
  rcases le_total m (width C.z) with e|e
  · exact le_min (e.trans H.left.lower) (e.trans H.right.lower)
  apply le_min
  · apply H.left.max _ e (by linarith)
    intro x hx hx'
    exact h _ (by simp [abs_of_nonneg hx,hx'])
  apply H.right.max _ e (by linarith)
  intro x hx hx'
  exact h _ (by simp [abs_of_nonneg hx,hx'])

theorem Arc.heavy (H : Arc C l r) (h : min l r < 60) : 5/16 < C.z := by
  have he := (le_min H.left.lower H.right.lower).trans_lt h
  unfold width at he
  split at he <;> linarith

theorem Arc.weak (H : Arc C l r) (h : min l r < 60) (e : Against C E σ q) :
    114.9 - max l r ≤ q + width E.z := by
  have hw := (width_spec E.hz E.le).2.1
  by_contra! hn
  have hh : width C.z ≤ 66.4-q := by
    linarith [H.left.lower,le_max_left l r]
  have he : Side C σ (66.4-q) :=
    fun _ h0 h' => e.weak (H.heavy h).le h0 (by linarith)
  rcases e.sign with es|es
  · rw [es] at he
    linarith [H.right.max _ hh (by linarith [e.pos]) he,le_max_right l r]
  rw [es] at he
  linarith [H.left.max _ hh (by linarith [e.pos]) he,le_max_left l r]

end Piercing.Inside

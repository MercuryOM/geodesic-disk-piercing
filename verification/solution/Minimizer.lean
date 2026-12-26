import Arc
open Set
open scoped ENNReal
noncomputable section
namespace Piercing

def paths (P : Set Plane) (x : Plane) (r : ℝ) : Set (ℝ → Plane) :=
  {f | (∀ t, f t ∈ P) ∧ f 0 = x ∧ speed f r}

theorem compact_paths {P : Set Plane} (hp : IsCompact P) (x : Plane) (r : ℝ) :
    IsCompact (paths P x r) := by
  let A := (univ : Set ℝ).pi (fun _ => P)
  let B := {f : ℝ → Plane | f 0 = x}
  let C (a b : ℝ) := {f : ℝ → Plane | dist (f a) (f b) ≤ r * dist a b}
  have hA : IsCompact A := isCompact_univ_pi fun _ => hp
  have hB : IsClosed B := isClosed_eq (continuous_apply _) continuous_const
  have hC (a b : ℝ) : IsClosed (C a b) :=
    isClosed_le ((continuous_apply a).dist (continuous_apply b)) continuous_const
  have e : paths P x r = A ∩ (B ∩ ⋂ a ∈ timeSet, ⋂ b ∈ timeSet, C a b) := by
    ext f
    simp only [paths,A,B,C,speed,mem_pi,mem_univ,true_implies,mem_inter_iff,mem_iInter,mem_ofPred_eq]
  rw [e]
  exact hA.inter_right (hB.inter (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_iInter fun b => isClosed_iInter fun _ => hC a b))

theorem path_below {P : Set Plane} {x y : Plane} {r : ℝ}
    (h : lengthDist P x y < ENNReal.ofReal r) :
    ∃ f ∈ paths P x r, f 1 = y := by
  unfold lengthDist at h
  obtain ⟨g,hg⟩ := iInf_lt_iff.mp h
  obtain ⟨⟨hc,hm,h0,h1⟩,hv⟩ := iInf_lt_iff.mp hg
  have hb : BoundedVariationOn g timeSet := ne_top_of_lt (hv.trans_le le_top)
  obtain ⟨f,hf,e0,e1,hs⟩ := reparametrize hc hm hb
  exact ⟨f,⟨hf,e0.trans h0,hs.mono ((ENNReal.lt_ofReal_iff_toReal_lt hb).mp hv).le⟩,e1.trans h1⟩

/-- Compactness in the pointwise product topology suffices: every limit
    obeys every two-time speed inequality, hence is continuous on [0,1]. -/
theorem path_at_bound {P : Set Plane} (hp : IsCompact P) {x y : Plane} {r : ℝ}
    (hr : 0 ≤ r) (h : lengthDist P x y ≤ ENNReal.ofReal r) :
    ∃ f ∈ paths P x r, f 1 = y := by
  let F (s : Set.Ioi r) := paths P x s.val ∩ {f | f 1 = y}
  have hcomp (s : Set.Ioi r) : IsCompact (F s) :=
    (compact_paths hp x s).inter_right (isClosed_eq (continuous_apply _) continuous_const)
  have hne (s : Set.Ioi r) : (F s).Nonempty := by
    obtain ⟨f,hf,e⟩ := path_below
      (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt s.property)).mpr s.property))
    exact ⟨f,hf,e⟩
  have hm : Monotone F := by
    rintro a b hab f ⟨⟨h1,h2,h3⟩,e⟩
    exact ⟨⟨h1,h2,h3.mono hab⟩,e⟩
  have hd : Directed (· ⊇ ·) F := fun a b =>
    ⟨min a b,hm (min_le_left a b),hm (min_le_right a b)⟩
  let s : Set.Ioi r := ⟨r+1,by simp⟩
  let _ : Nonempty (Set.Ioi r) := ⟨s⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd hne hcomp (fun a => (hcomp a).isClosed)
  have hg := mem_iInter.mp hf
  obtain ⟨⟨hg1,hg2,_⟩,e⟩ := hg s
  refine ⟨f,⟨hg1,hg2,?_⟩,e⟩
  intro a ha b hb
  by_cases hab : a = b
  · simp [hab]
  have hd' := dist_pos.mpr hab
  apply (div_le_iff₀ hd').mp
  exact le_of_forall_gt_imp_ge_of_dense fun t ht =>
    (div_le_iff₀ hd').mpr ((hg ⟨t,ht⟩).1.2.2 a ha b hb)

theorem disk_image {P : Set Plane} (hp : IsCompact P) (c : Plane) {r : ℝ}
    (hr : 0 ≤ r) : geoDisk P c r = (fun f => f 1) '' paths P c r := by
  ext y
  constructor
  · intro h
    exact path_at_bound hp hr h.2
  · rintro ⟨f,⟨hf,h0,hs⟩,rfl⟩
    refine ⟨hf 1,?_⟩
    rw [← h0]
    exact hs.length_le hr (fun t _ => hf t)

theorem compact_disk {P : Set Plane} (hp : IsCompact P) (c : Plane) {r : ℝ}
    (hr : 0 ≤ r) : IsCompact (geoDisk P c r) := by
  rw [disk_image hp c hr]
  exact (compact_paths hp c r).image (continuous_apply _)

#print axioms path_at_bound
#print axioms compact_disk
end Piercing


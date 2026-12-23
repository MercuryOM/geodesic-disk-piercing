import Fan
open Set
namespace Piercing
variable {S : Set Plane} {x y z : Plane}

structure Directions (S : Set Plane) : Prop where
  units : ∀ u ∈ S, ‖u‖ = 1
  nonopp : ∀ u ∈ S, ∀ v ∈ S, u+v ≠ 0

theorem Directions.subset (h : Directions S) {T : Set Plane} (e : T ⊆ S) : Directions T :=
  ⟨fun _ a => h.units _ (e a),fun _ a _ b => h.nonopp _ (e a) _ (e b)⟩

theorem Directions.indep (h : Directions S) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) : det2 x y ≠ 0 := by
  intro e
  obtain ⟨t,ht⟩ := parallel_of_zero (h.units _ hx) e
  have h1 := h.units _ hy
  rw [ht,norm_smul,Real.norm_eq_abs,h.units _ hx,mul_one] at h1
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h1 with a|a
  · rw [a,one_smul] at ht
    exact hne ht.symm
  exact h.nonopp _ hx _ hy (by rw [ht,a,neg_smul,one_smul,add_neg_cancel])

def Triple (S : Set Plane) := ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, Surround u v w
def SingleFan (S : Set Plane) :=
  ∃ u ∈ S, ∃ v ∈ S, (u = v ∨ 0 < det2 u v) ∧ ∀ x ∈ S, InFan u v x

/-- Maintain two extremal rays until the inserted ray closes a strictly
    oriented cycle. Multiple disks on the same ray cause no division. -/
theorem Directions.fan (hf : S.Finite) (h : Directions S) (hne : S.Nonempty)
    (hn : ¬ Triple S) : SingleFan S := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty hne).elim
  | @insert w T hw ht ih =>
    have w' := mem_insert w T
    have sub : T ⊆ insert w T := subset_insert _ _
    by_cases hT : T.Nonempty
    · have hno : ¬ Triple T := by
        rintro ⟨i,hi,j,hj,k,hk,e⟩
        exact hn ⟨i,sub hi,j,sub hj,k,sub hk,e⟩
      obtain ⟨u,hu,v,hv,hdir,all⟩ := ih (h.subset sub) hT hno
      have e1 := h.indep (sub hu) w' (by rintro rfl; contradiction)
      have e2 := h.indep w' (sub hv) (by rintro rfl; contradiction)
      have extend (a b : Plane) (ha : a ∈ insert w T) (hb : b ∈ insert w T)
          (hab : 0 < det2 a b) (h1 : InFan a b u) (h2 : InFan a b v)
          (h3 : InFan a b w) : SingleFan (insert w T) := by
        refine ⟨a,ha,b,hb,Or.inr hab,?_⟩
        rintro x (rfl|hx)
        · exact h3
        exact h1.nest h2 (all x hx)
      have huv : 0 ≤ det2 u v := hdir.elim (by rintro rfl; simp) (·.le)
      rcases e1.lt_or_gt with a|a <;> rcases e2.lt_or_gt with b|b
      · have h' : 0 < det2 u v := hdir.elim (by rintro rfl; rw [det_flip] at b; linarith) id
        exact (hn ⟨u,sub hu,v,sub hv,w,w',h',by rw [det_flip];linarith,by rw [det_flip];linarith⟩).elim
      · exact extend w v w' (sub hv) b ((fan_iff b).mpr ⟨by rw [det_flip];linarith,huv⟩)
          (InFan.right _ _) (InFan.left _ _)
      · exact extend u w (sub hu) w' a (InFan.left _ _)
          ((fan_iff a).mpr ⟨huv,by rw [det_flip];linarith⟩) (InFan.right _ _)
      · have h' : 0 < det2 u v := hdir.elim (by rintro rfl;rw [det_flip] at b;linarith) id
        exact extend u v (sub hu) (sub hv) h' (InFan.left _ _) (InFan.right _ _)
          ((fan_iff h').mpr ⟨a.le,b.le⟩)
    · refine ⟨w,w',w,w',Or.inl rfl,?_⟩
      rintro x (rfl|hx)
      · exact InFan.left _ _
      exact (hT ⟨x,hx⟩).elim

#print axioms Directions.fan
end Piercing

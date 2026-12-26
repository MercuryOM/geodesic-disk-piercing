import Domain
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
open Set
open scoped ENNReal
noncomputable section
namespace Piercing

abbrev timeSet : Set ℝ := Icc 0 1
theorem start_mem : (0:ℝ) ∈ timeSet := ⟨le_rfl,zero_le_one⟩
theorem end_mem : (1:ℝ) ∈ timeSet := ⟨zero_le_one,le_rfl⟩

def speed (f : ℝ → Plane) (r : ℝ) : Prop :=
  ∀ a ∈ timeSet, ∀ b ∈ timeSet, dist (f a) (f b) ≤ r * dist a b

theorem speed.mono {f : ℝ → Plane} {r s : ℝ} (h : speed f r) (hrs : r ≤ s) :
    speed f s := fun a ha b hb => (h a ha b hb).trans (mul_le_mul_of_nonneg_right hrs dist_nonneg)

theorem speed.length_le {P : Set Plane} {f : ℝ → Plane} {r : ℝ}
    (h : speed f r) (hr : 0 ≤ r) (hm : MapsTo f timeSet P) :
    lengthDist P (f 0) (f 1) ≤ ENNReal.ofReal r := by
  have hl : LipschitzOnWith ⟨r,hr⟩ f timeSet := LipschitzOnWith.of_dist_le_mul h
  refine iInf_le_of_le f (iInf_le_of_le ⟨hl.continuousOn,hm,rfl,rfl⟩ ?_)
  have hv := hl.comp_eVariationOn_le (mapsTo_id timeSet)
  refine le_trans ?_ (ENNReal.coe_nnreal_eq (⟨r,hr⟩ : NNReal)).le
  simpa [timeSet,eVariationOn_id_Icc] using hv

private theorem variation_dist {g : ℝ → Plane} (hb : BoundedVariationOn g timeSet)
    {a b : ℝ} (ha : a ∈ timeSet) (hc : b ∈ timeSet) :
    dist (g a) (g b) ≤ dist (variationOnFromTo g timeSet 0 a)
      (variationOnFromTo g timeSet 0 b) := by
  wlog h : a ≤ b generalizing a b
  · rw [dist_comm,dist_comm (variationOnFromTo _ _ _ _)]
    exact this hc ha (le_of_not_ge h)
  have hl := hb.locallyBoundedVariationOn
  rw [dist_comm (variationOnFromTo _ _ _ _),Real.dist_eq,
    variationOnFromTo.sub_right hl start_mem hc ha,
    abs_of_nonneg (variationOnFromTo.nonneg_of_le g timeSet h),
    variationOnFromTo.eq_of_le g timeSet h,dist_edist]
  apply ENNReal.toReal_mono (hl a b ha hc)
  exact eVariationOn.edist_le _ ⟨ha,le_rfl,h⟩ ⟨hc,h,le_rfl⟩

/-- Pick any preimage for each arclength. Flat intervals cannot change the point. -/
theorem reparametrize {P : Set Plane} {g : ℝ → Plane}
    (hc : ContinuousOn g timeSet) (hm : MapsTo g timeSet P)
    (hb : BoundedVariationOn g timeSet) :
    ∃ f : ℝ → Plane, (∀ t, f t ∈ P) ∧ f 0 = g 0 ∧ f 1 = g 1 ∧
      speed f (eVariationOn g timeSet).toReal := by
  let v := variationOnFromTo g timeSet 0
  let L := (eVariationOn g timeSet).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have h0 : v 0 = 0 := variationOnFromTo.self _ _ _
  have h1 : v 1 = L := by
    unfold v L timeSet
    rw [variationOnFromTo.eq_of_le g _ zero_le_one,inter_self]
  have hv : ContinuousOn v timeSet := fun x hx =>
    (hb.continuousWithinAt_variationOnFromTo_iff start_mem hx).mpr (hc x hx)
  have pick : ∀ t : ℝ, ∃ a ∈ timeSet, t ∈ timeSet → v a = L*t := by
    intro t
    by_cases ht : t ∈ timeSet
    · have ht' : L*t ∈ Icc (v 0) (v 1) := by
        rw [h0,h1]
        exact ⟨mul_nonneg hL ht.1,mul_le_of_le_one_right hL ht.2⟩
      obtain ⟨a,ha,e⟩ := intermediate_value_Icc zero_le_one hv ht'
      exact ⟨a,ha,fun _ => e⟩
    exact ⟨0,start_mem,fun h => (ht h).elim⟩
  choose a ha he using pick
  refine ⟨fun t => g (a t), fun t => hm (ha t), ?_, ?_, ?_⟩
  · have h := variation_dist hb (ha 0) start_mem
    change dist _ _ ≤ dist (v _) (v _) at h
    simpa [he 0 start_mem,h0] using h
  · have h := variation_dist hb (ha 1) end_mem
    change dist _ _ ≤ dist (v _) (v _) at h
    simpa [he 1 end_mem,h1] using h
  · intro x hx y hy
    have h := variation_dist hb (ha x) (ha y)
    change dist _ _ ≤ dist (v _) (v _) at h
    rw [he x hx,he y hy,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hL] at h
    exact h

#print axioms reparametrize
#print axioms speed.length_le
end Piercing



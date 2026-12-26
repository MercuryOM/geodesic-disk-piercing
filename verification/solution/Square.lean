import Checks
import LowerArithmetic
open Set
noncomputable section
namespace Piercing

theorem pos_r (i : Idx) : 0 < ((disks i).r : ℝ) := by
  have h := all_good i
  unfold good at h
  exact_mod_cast (of_decide_eq_true h).1

theorem in_square (i : Idx) (p : Plane) (h : (disks i).hit p) : p ∈ square := by
  have hh := pow_le_pow_left₀ dist_nonneg h 2
  rw [dist_comm, dist_sq] at hh
  have hh' : (p 0 - (disks i).x)^2 + (p 1 - (disks i).y)^2 ≤ ((disks i).r:ℝ)^2 := hh
  have b := all_good i
  unfold good at b
  obtain ⟨_,lo,hi,lo',hi'⟩ := of_decide_eq_true b
  intro j
  fin_cases j
  · exact box_bound _ _ _ _ (sq_bound _ _ _ hh' (pos_r i).le)
      (by exact_mod_cast lo) (by exact_mod_cast hi)
  · rw [add_comm] at hh'
    exact box_bound _ _ _ _ (sq_bound _ _ _ hh' (pos_r i).le)
      (by exact_mod_cast lo') (by exact_mod_cast hi')

theorem center_mem (i : Idx) : (disks i).center ∈ square :=
  in_square i _ (by unfold Disc.hit; rw [dist_self]; exact (pos_r i).le)

theorem square_visible {x y : Plane} (hx : x ∈ square) (hy : y ∈ square) :
    MapsTo (linePt x y) (Icc 0 1) square := by
  intro t ht j
  simpa [linePt] using box_mix _ _ _ _ (hx j) (hy j) ht.1 ht.2

theorem family_iff (i : Idx) (p : Plane) : p ∈ family i ↔ (disks i).hit p := by
  constructor
  · rintro ⟨_,hp⟩
    apply (ENNReal.ofReal_le_ofReal_iff (pos_r i).le).mp
    rw [← edist_dist]
    exact (length_lower _ _ _).trans hp
  · intro hp
    have h := in_square i p hp
    refine ⟨h, ?_⟩
    rw [length_visible (square_visible (center_mem i) h), edist_dist]
    exact ENNReal.ofReal_le_ofReal hp

theorem meet_pair (i j : Idx) : (family i ∩ family j).Nonempty := by
  let a := (disks i).center
  let b := (disks j).center
  let r : ℝ := (disks i).r
  let s : ℝ := (disks j).r
  let t := r/(r+s)
  have hr : 0 < r := pos_r i
  have hs : 0 < s := pos_r j
  have h := all_pairs i j
  unfold closePair at h
  have hd2 : dist a b ^ 2 ≤ (r+s)^2 := by
    rw [dist_sq]
    change (((disks i).x : ℝ) - (disks j).x)^2 + (((disks i).y : ℝ) - (disks j).y)^2 ≤ _
    unfold r s
    exact_mod_cast of_decide_eq_true h
  have hd : dist a b ≤ r+s := by nlinarith
  have ht : 0 ≤ t ∧ t ≤ 1 := ratio_bounds r s hr hs
  refine ⟨linePt a b t, (family_iff i _).mpr ?_, (family_iff j _).mpr ?_⟩
  · change dist a (linePt a b t) ≤ r
    have e := line_dist a b 0 t
    rw [line_zero, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1] at e
    rw [e]
    exact ratio_left r s _ hr hs hd
  · change dist b (linePt a b t) ≤ s
    have e := line_dist a b 1 t
    rw [line_one, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)] at e
    rw [e]
    exact ratio_right r s _ hr hs hd

def site (j : Fin 4) : Plane := pt (sites j).1 (sites j).2

theorem site_hit (i : Idx) (j : Fin 4)
    (h : atSite (disks i) (sites j).1 (sites j).2 = true) : site j ∈ family i := by
  apply (family_iff i _).mpr
  unfold Disc.hit
  have he : dist (disks i).center (site j) ^ 2 ≤ ((disks i).r:ℝ)^2 := by
    rw [dist_sq]
    unfold atSite at h
    change (((disks i).x : ℝ) - (sites j).1)^2 + (((disks i).y : ℝ) - (sites j).2)^2 ≤ _
    exact_mod_cast of_decide_eq_true h
  nlinarith [pos_r i]

theorem four : Pierces family square 4 := by
  refine ⟨site, ?_, ?_⟩
  · have e : ∀ j, ∃ i, atSite (disks i) (sites j).1 (sites j).2 = true := by decide +kernel
    intro j
    obtain ⟨i,h⟩ := e j
    exact (site_hit i j h).1
  · intro i
    obtain ⟨j,h⟩ := all_sites i
    exact ⟨j,site_hit i j h⟩

#print axioms family_iff
#print axioms meet_pair
#print axioms four
end Piercing

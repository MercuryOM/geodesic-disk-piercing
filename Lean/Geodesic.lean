import Access
import Minimizer
open Set
open scoped ENNReal
noncomputable section
namespace Piercing

/-- Use on domain points; finite_length supplies the conversion proof. -/
def d (P : Set Plane) (x y : Plane) := (lengthDist P x y).toReal

variable {P : Set Plane} {x y z : Plane}

theorem d_nonneg (P : Set Plane) (x y : Plane) : 0 ≤ d P x y := ENNReal.toReal_nonneg

theorem d_symm (P : Set Plane) (x y : Plane) : d P x y = d P y x := by
  unfold d
  rw [length_symm]

theorem d_self (hx : x ∈ P) : d P x x = 0 := by simp [d,length_self hx]

theorem ofReal_d (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) :
    ENNReal.ofReal (d P x y) = lengthDist P x y := ENNReal.ofReal_toReal (finite_length hp hx hy)

theorem d_triangle (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) :
    d P x z ≤ d P x y + d P y z := by
  have a := finite_length hp hx hy
  have b := finite_length hp hy hz
  unfold d
  rw [← ENNReal.toReal_add a b]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨a,b⟩) (length_triangle P x y z)

theorem euclidean_le (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) :
    dist x y ≤ d P x y := by
  rw [dist_edist]
  exact ENNReal.toReal_mono (finite_length hp hx hy) (length_lower P x y)

theorem Visible.eq_dist (h : Visible P x y) : d P x y = dist x y := by
  rw [d,length_visible h,dist_edist]

theorem disk_iff (hp : SimpleRegion P) (hx : x ∈ P) {r : ℝ} (hr : 0 ≤ r) :
    y ∈ geoDisk P x r ↔ y ∈ P ∧ d P x y ≤ r := by
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro hy
  rw [← ofReal_d hp hx hy,ENNReal.ofReal_le_ofReal_iff hr]

theorem speed.subdist {f : ℝ → Plane} {r : ℝ} (h : speed f r) (hr : 0 ≤ r)
    (hm : MapsTo f timeSet P) {a b : ℝ} (ha : a ∈ timeSet) (hb : b ∈ timeSet) :
    d P (f a) (f b) ≤ r * dist a b := by
  let u := fun t : ℝ => a+t*(b-a)
  have hu : MapsTo u timeSet timeSet := by
    rintro t ⟨ht,ht'⟩
    unfold u
    constructor
    · nlinarith [ha.1,hb.1]
    · nlinarith [ha.2,hb.2]
  have hs : speed (f ∘ u) (r * dist a b) := by
    intro t ht s hS
    refine (h _ (hu ht) _ (hu hS)).trans ?_
    have e : u t - u s = (a-b)*(s-t) := by unfold u; ring
    rw [Real.dist_eq,e,abs_mul,abs_sub_comm s t,Real.dist_eq,Real.dist_eq,mul_assoc]
  have hv := hs.length_le (mul_nonneg hr dist_nonneg) (hm.comp hu)
  have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv
  rw [ENNReal.toReal_ofReal (mul_nonneg hr dist_nonneg)] at h'
  simpa [d,u] using h'

structure Geodesic (P : Set Plane) (x y : Plane) (f : ℝ → Plane) : Prop where
  inside : MapsTo f timeSet P
  start : f 0 = x
  finish : f 1 = y
  proportional : ∀ a ∈ timeSet, ∀ b ∈ timeSet, d P (f a) (f b) = d P x y * dist a b

theorem exists_geodesic (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) :
    ∃ f, Geodesic P x y f := by
  obtain ⟨f,⟨hf,h0,hs⟩,h1⟩ := path_at_bound hp.1 (d_nonneg P x y) (ofReal_d hp hx hy).ge
  have hm : MapsTo f timeSet P := fun t _ => hf t
  have H := fun {a b : ℝ} (ha : a ∈ timeSet) (hb : b ∈ timeSet) =>
    hs.subdist (d_nonneg _ _ _) hm ha hb
  refine ⟨f,hm,h0,h1,?_⟩
  intro a ha b hb
  wlog hab : a ≤ b generalizing a b
  · rw [d_symm,dist_comm]
    exact this b hb a ha (le_of_not_ge hab)
  refine le_antisymm (H ha hb) ?_
  have hL := H start_mem ha
  have hR := H hb end_mem
  rw [h0,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ha.1] at hL
  rw [h1,dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hb.2)] at hR
  rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith only [hL,hR,d_triangle hp hx (hf a) hy,d_triangle hp (hf a) (hf b) hy]

#print axioms d_triangle
#print axioms disk_iff
#print axioms exists_geodesic
end Piercing

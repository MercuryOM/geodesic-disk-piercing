import Glue
import Radial
open Set
open scoped RealInnerProductSpace
namespace Piercing

variable {P : Set Plane} {x y z : Plane} {F : Plane → Plane}

private theorem on_ray (hF : Radial P x F) (hp : SimpleRegion P)
    (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) {v : Plane}
    (a : Step P x y v) (b : Step P x z v) : dist (F y) (F z) ≤ d P y z := by
  rw [hF.along y hy v a,hF.along z hz v b,dist_eq_norm,← sub_smul,norm_smul,
    norm_unit a.ne,mul_one,Real.norm_eq_abs,abs_le]
  have h := d_triangle hp hx hz hy
  rw [d_symm P z y] at h
  constructor <;> linarith [d_triangle hp hx hy hz]

theorem Radial.nonexpansive (hF : Radial P x F) (hp : SimpleRegion P) (hx : x ∈ P)
    (hy : y ∈ P) (hz : z ∈ P) : dist (F y) (F z) ≤ d P y z := by
  obtain ⟨V,hv⟩ := corners_exist hp
  obtain ⟨f,hf⟩ := exists_geodesic hp hy hz
  let _ := hv.1.to_subtype
  let S : Option (↥V) → Set ℝ
    | none => {t ∈ timeSet | Visible P x (f t)}
    | some v => {t ∈ timeSet | Step P x (f t) v}
  have hc := hf.continuous hp
  have hd (w : Plane) (hw : w ∈ P) : ContinuousOn (fun t => d P w (f t)) timeSet :=
    (continuous_distance hp hw).comp hc hf.inside
  have hcl : ∀ i, IsClosed (S i) := by
    intro i
    cases i with
    | none =>
      have e : S none = {t ∈ timeSet | d P x (f t) ≤ dist x (f t)} := by
        ext t
        change (_ ∧ _) ↔ (_ ∧ _)
        apply and_congr_right
        intro ht
        rw [visible_eq hp hx (hf.inside ht)]
        exact ⟨Eq.le,fun h => h.antisymm (euclidean_le hp hx (hf.inside ht))⟩
      rw [e]
      exact isClosed_Icc.isClosed_le (hd x hx)
        ((show Continuous (fun a : Plane => dist x a) by fun_prop).comp_continuousOn hc)
    | some v =>
      have hvm := frontier_subset_iff_isClosed.mpr hp.1.isClosed (hv.2.1 v.property)
      by_cases h : v.val ≠ x ∧ Visible P x v
      · have e : S (some v) =
            {t ∈ timeSet | d P x v + d P v (f t) ≤ d P x (f t)} := by
          ext t
          change (_ ∧ _) ↔ (_ ∧ _)
          apply and_congr_right
          intro ht
          exact ⟨fun a => a.eq.le,fun a =>
            ⟨hvm,h.1,h.2,a.antisymm (d_triangle hp hx hvm (hf.inside ht))⟩⟩
        rw [e]
        exact isClosed_Icc.isClosed_le (continuousOn_const.add (hd _ hvm)) (hd x hx)
      · have e : S (some v) = ∅ :=
          eq_empty_of_forall_notMem fun _ a => h ⟨a.2.ne,a.2.vis⟩
        rw [e]
        exact isClosed_empty
  have cover (t : ℝ) (ht : t ∈ timeSet) : ∃ i, t ∈ S i := by
    by_cases h : Visible P x (f t)
    · exact ⟨none,ht,h⟩
    obtain ⟨v,hm,hn,hw,he⟩ := through_vertex hp hv hx (hf.inside ht) h
    exact ⟨some ⟨v,hm⟩,ht,frontier_subset_iff_isClosed.mpr hp.1.isClosed (hv.2.1 hm),
      hn,hw,by rw [hw.eq_dist]; exact he⟩
  have localBound : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, dist (F (f a)) (F (f b)) ≤ d P y z * dist a b := by
    rintro (_|v) a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
    · rw [hF.direct (hf.inside ha) ha',hF.direct (hf.inside hb) hb',dist_sub_right,
        ← hf.proportional a ha b hb]
      exact euclidean_le hp (hf.inside ha) (hf.inside hb)
    · rw [← hf.proportional a ha b hb]
      exact on_ray hF hp hx (hf.inside ha) (hf.inside hb) ha' hb'
  simpa only [hf.start,hf.finish] using
    finite_glue S hcl cover (fun t => F (f t)) (d P y z) (d_nonneg _ _ _) localBound

theorem Radial.project (hF : Radial P x F) (hp : SimpleRegion P) (hx : x ∈ P)
    (hy : y ∈ P) (hz : z ∈ P) {u : Plane} (hu : ‖u‖ = 1) (e : F y = d P x y • u) :
    d P x y - ⟪u, F z⟫ ≤ d P y z := by
  have h := real_inner_le_norm u (F y - F z)
  rw [inner_sub_right,hu,one_mul,← dist_eq_norm] at h
  have hv : ⟪u,F y⟫ = d P x y := by
    rw [e,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
    ring
  rw [hv] at h
  exact h.trans (hF.nonexpansive hp hx hy hz)

#print axioms Radial.nonexpansive
#print axioms Radial.project
end Piercing

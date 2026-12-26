import Bend
open Set
noncomputable section
namespace Piercing

def unitDir (x v : Plane) : Plane := (dist x v)⁻¹ • (v-x)

def UniqueAt (P : Set Plane) (x : Plane) : Prop :=
  ∀ y ∈ P, ∀ p ∈ P, ∀ q ∈ P,
    d P x p + d P p y = d P x y → d P x q + d P q y = d P x y →
    d P x p = d P x q → p = q

structure Step (P : Set Plane) (x y v : Plane) : Prop where
  mem : v ∈ P
  ne : v ≠ x
  vis : Visible P x v
  eq : d P x v + d P v y = d P x y

structure Radial (P : Set Plane) (x : Plane) (F : Plane → Plane) : Prop where
  origin : F x = 0
  along : ∀ y ∈ P, ∀ v, Step P x y v → F y = d P x y • unitDir x v

variable {P : Set Plane} {x y v w : Plane} {F : Plane → Plane}

theorem norm_unit (h : v ≠ x) : ‖unitDir x v‖ = 1 := by
  rw [unitDir,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr dist_nonneg),
    ← dist_eq_norm,dist_comm v x,inv_mul_cancel₀ (dist_ne_zero.mpr h.symm)]

theorem dir_mul (h : v ≠ x) : dist x v • unitDir x v = v-x := by
  rw [unitDir,smul_smul,mul_inv_cancel₀ (dist_ne_zero.mpr h.symm),one_smul]

theorem step_exists (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) (hne : y ≠ x) :
    ∃ v, Step P x y v := by
  by_cases hvis : Visible P x y
  · exact ⟨y,hy,hne,hvis,by rw [d_self hy,add_zero]⟩
  obtain ⟨V,hV⟩ := corners_exist hp
  obtain ⟨w,hw,hn,hv,he⟩ := through_vertex hp hV hx hy hvis
  exact ⟨w,frontier_subset_iff_isClosed.mpr hp.1.isClosed (hV.2.1 hw),hn,hv,
    by rw [hv.eq_dist]; exact he⟩

theorem Step.ne_target (a : Step P x y v) (hx : x ∈ P) : y ≠ x := by
  intro hxy
  subst y
  have e := a.eq
  rw [a.vis.eq_dist,d_self hx] at e
  linarith [dist_pos.mpr a.ne.symm,d_nonneg P v x]

private theorem same_dir_aux (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P)
    (hu : UniqueAt P x) (a : Step P x y v) (b : Step P x y w)
    (hle : d P x v ≤ d P x w) : unitDir x v = unitDir x w := by
  have hv := (dist_pos.mpr a.ne.symm).trans_eq a.vis.eq_dist.symm
  have hw := hv.trans_le hle
  let t := d P x v / d P x w
  have ht : t ∈ timeSet := ⟨div_nonneg hv.le hw.le,(div_le_one hw).mpr hle⟩
  obtain ⟨f,hf⟩ := exists_geodesic hp hx b.mem
  have eq := hf.from_start ht
  change d P x (f t) = d P x v / d P x w * d P x w at eq
  rw [div_mul_cancel₀ _ hw.ne'] at eq
  have sub := hf.split start_mem ht end_mem ht.1 ht.2
  rw [hf.start,hf.finish] at sub
  have hh := hf.inside ht
  have he : d P x (f t) + d P (f t) y = d P x y := by
    linarith [b.eq,d_triangle hp hx hh hy,d_triangle hp hh b.mem hy]
  have H := hu y hy v a.mem (f t) hh a.eq he eq.symm
  rw [hf.line hp b.vis.eq_dist ht] at H
  apply (smul_right_injective Plane hv.ne')
  calc
    d P x v • unitDir x v = v-x := by rw [a.vis.eq_dist,dir_mul a.ne]
    _ = t • (w-x) := by nth_rw 1 [H]; simp [linePt]
    _ = d P x v • unitDir x w := by
      unfold t unitDir
      rw [b.vis.eq_dist,smul_smul,div_eq_mul_inv]

theorem radial_exists (hp : SimpleRegion P) (hx : x ∈ P) (hu : UniqueAt P x) :
    ∃ F, Radial P x F := by
  have ex : ∀ z, ∃ p : Plane, (z = x → p = 0) ∧
      (z ∈ P → ∀ v, Step P x z v → p = d P x z • unitDir x v) := by
    intro z
    by_cases hz : z ∈ P ∧ z ≠ x
    · obtain ⟨v,hv⟩ := step_exists hp hx hz.1 hz.2
      refine ⟨d P x z • unitDir x v,fun h => (hz.2 h).elim,?_⟩
      intro _ w hw
      apply congrArg (fun u : Plane => d P x z • u)
      rcases le_total (d P x v) (d P x w) with h|h
      · exact same_dir_aux hp hx hz.1 hu hv hw h
      · exact (same_dir_aux hp hx hz.1 hu hw hv h).symm
    exact ⟨0,fun _ => rfl,fun h _ a => (hz ⟨h,a.ne_target hx⟩).elim⟩
  choose F h0 hf using ex
  exact ⟨F,h0 _ rfl,hf⟩

theorem Radial.direct (hF : Radial P x F) (hy : y ∈ P) (h : Visible P x y) :
    F y = y-x := by
  by_cases e : y = x
  · rw [e,hF.origin,sub_self]
  rw [hF.along y hy y ⟨hy,e,h,by rw [d_self hy,add_zero]⟩,h.eq_dist,dir_mul e]

theorem Radial.norm (hF : Radial P x F) (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P) :
    ‖F y‖ = d P x y := by
  by_cases e : y = x
  · rw [e,hF.origin,norm_zero,d_self hx]
  obtain ⟨v,hv⟩ := step_exists hp hx hy e
  rw [hF.along _ hy _ hv,norm_smul,norm_unit hv.ne,mul_one,Real.norm_eq_abs,abs_of_nonneg (d_nonneg _ _ _)]

#print axioms radial_exists
#print axioms Radial.norm
end Piercing


import Voronoi
import Geometry3
import Mathlib.Analysis.Convex.Topology
open Set
namespace Piercing.Simplified
variable {K P : Set Plane} {o c u : Plane} {p : Fin 4 → Plane} {f : Plane → ℝ}
  {B D r : ℝ} {F : Plane → Plane}

/-- A direction supplies one visible endpoint, one station and one loss bound. -/
def Rays (K : Set Plane) (o : Plane) (p : Fin 4 → Plane) (f : Plane → ℝ) (B : ℝ) :=
  ∀ u : Plane, ‖u‖ = 1 → ∃ D σ : ℝ, ∃ i, 0 < D ∧ D ≤ B ∧ o+D • u ∈ K ∧
    dist (D • u) (p i) ≤ D-σ ∧ ∀ z : ℝ, D ≤ z → z-σ ≤ f (z • u)

theorem Rays.exterior (h : Rays K o p f B) (bp : 0 < B)
    (x : Plane) (far : B ≤ ‖x‖) : ∃ i, dist x (p i) ≤ f x := by
  have hx := bp.trans_le far
  let u := ‖x‖⁻¹ • x
  have eq : ‖x‖ • u = x := smul_inv_smul₀ hx.ne' _
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']
  obtain ⟨D,σ,i,_,bd,_,near,lo⟩ := h u hu
  have le := bd.trans far
  have a := lo _ le
  rw [eq] at a
  have d : dist x (D • u) = ‖x‖ - D := by
    rw [← eq,dist_eq_norm,← sub_smul,norm_smul,hu,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr le),eq]
  exact ⟨i,by linarith only [dist_triangle x (D • u) (p i),near,a,d]⟩

theorem prefix_interior (cv : Convex ℝ K) (ho : o ∈ interior K) (sub : K ⊆ P)
    (hd : 0 < D) (cut : o+D • u ∈ K) :
    ∀ z : ℝ, 0 ≤ z → z < D → o+z • u ∈ interior P := by
  intro z hz h
  have c := cv.combo_interior_self_mem_interior ho cut
    (sub_pos.mpr ((div_lt_one hd).mpr h)) (div_nonneg hz hd.le) (by ring)
  rw [smul_add,smul_smul,div_mul_cancel₀ _ hd.ne',sub_smul,one_smul] at c
  apply interior_mono sub
  convert c using 1
  module

structure Plan (P K : Set Plane) (o : Plane) (p : Fin 4 → Plane)
    (f : Plane → ℝ) (B : ℝ) : Prop where
  convex : Convex ℝ K
  origin : o ∈ interior K
  sub : K ⊆ P
  sites : ∀ i, o+p i ∈ K
  positive : 0 < B
  lower : ∀ x, 0 ≤ f x
  lip : ∀ x y, f y ≤ f x + dist y x
  edges : Edges p f
  rays : Rays K o p f B

theorem Plan.transfer (h : Plan P K o p f B) (g : SimpleRegion P)
    (hc : c ∈ P) (hr : 0 ≤ r) (rad : Radial P o F) (lo : f (F c) ≤ r) :
    ∃ i, o+p i ∈ geoDisk P c r := by
  have hoK := interior_subset h.origin
  have ho := h.sub hoK
  have vis {x : Plane} (hx : x ∈ K) (i : Fin 4) : Visible P x (o+p i) :=
    visible_iff.mpr ((h.convex.segment_subset hx (h.sites i)).trans h.sub)
  have near (hcK : c ∈ K) : ∃ i, o+p i ∈ geoDisk P c r := by
    obtain ⟨i,e⟩ := from_edges h.lower h.lip h.edges (h.rays.exterior h.positive) (F c)
    have v : Visible P o c := visible_iff.mpr ((h.convex.segment_subset hoK hcK).trans h.sub)
    refine ⟨i,(disk_iff g hc hr).mpr ⟨h.sub (h.sites i),?_⟩⟩
    rw [(vis hcK i).eq_dist,← dist_sub_right c (o+p i) o,add_sub_cancel_left,← rad.direct hc v]
    exact e.trans lo
  by_cases e : c = o
  · exact near (e.symm ▸ hoK)
  obtain ⟨v,hv⟩ := step_exists g ho hc e
  let u := unitDir o v
  have dir : F c = d P o c • u := rad.along _ hc _ hv
  obtain ⟨D,σ,i,dp,_,cut,close,low⟩ := h.rays u (norm_unit hv.ne)
  rcases le_total (d P o c) D with small|big
  · have hd : 0 < d P o c := (dist_pos.mpr (Ne.symm e)).trans_le (euclidean_le g ho hc)
    obtain ⟨hm,_,eq⟩ := rad.truncate g ho hc dir hd le_rfl
      (fun z hz hlt => prefix_interior h.convex h.origin h.sub dp cut z hz (hlt.trans_le small))
    have he : o+d P o c • u = c := dist_eq_zero.mp (le_antisymm (by
      linarith only [eq,euclidean_le g hm hc]) dist_nonneg)
    apply near
    rcases small.eq_or_lt with h'|h'
    · rw [h'] at he;exact he ▸ cut
    have mem := interior_subset (prefix_interior h.convex h.origin
      (Subset.rfl : K ⊆ K) dp cut _ hd.le h')
    rwa [he] at mem
  refine ⟨i,rad.far_hit g ho hc dir dp big (prefix_interior h.convex h.origin h.sub dp cut)
    hr (vis cut i) ?_⟩
  rw [dist_add_left]
  rw [dir] at lo
  linarith only [close,low _ big,lo]

theorem Plan.four {ι : Type*} {C : ι → Plane} {R : ι → ℝ}
    (h : Plan P K o p f B) (g : SimpleRegion P) (hc : ∀ i, C i ∈ P)
    (hr : ∀ i, 0 ≤ R i) (rad : Radial P o F) (lo : ∀ i, f (F (C i)) ≤ R i) :
    Pierces (fun i => geoDisk P (C i) (R i)) P 4 :=
  ⟨fun j => o+p j,fun j => h.sub (h.sites j),fun i => h.transfer g (hc i) (hr i) rad (lo i)⟩

#print axioms Rays.exterior
#print axioms Plan.four
end Piercing.Simplified


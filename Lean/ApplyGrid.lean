import Sites
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Grid

def place (o : Plane) (t : ℝ) (p : Plane) := o + t⁻¹ • p

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B t : ℝ} {F : Plane → Plane} {i j : ι} {u v U V W p : Plane} {r : Row}

theorem vector_direction (s : Supported P c R o ρ B F U V W) (i : ι) :
    ∃ u : Plane, ‖u‖ = 1 ∧ F (c i) = d P o (c i) • u := by
  by_cases h : c i = o
  · exact ⟨U,(s.minimum.directions s.radial).units _ s.first,
      by rw [h,s.radial.origin,d_self s.minimum.origin,zero_smul]⟩
  obtain ⟨w,hw⟩ := step_exists s.minimum.region s.minimum.origin (s.minimum.centers i) h
  exact ⟨unitDir o w,norm_unit hw.ne,s.radial.along _ (s.minimum.centers i) _ hw⟩

theorem placed {y : ℝ} (ht : 0 < t) (h : ‖p‖ ≤ y) :
    dist (place o t p) o ≤ y/t := by
  rw [place,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ht.le)

theorem rescale {x y : ℝ} (ht : 0 < t) (h : dist ((t*x) • u) p ≤ t*y) :
    dist (o+x • u) (place o t p) ≤ y := by
  rw [dist_eq_norm] at h
  rw [place,dist_add_left,dist_eq_norm]
  apply le_of_mul_le_mul_left _ ht
  have e := norm_smul t (x • u - t⁻¹ • p)
  rw [Real.norm_of_nonneg ht.le,smul_sub,smul_inv_smul₀ ht.ne',smul_smul] at e
  rw [← e]
  exact h

theorem inside_sites (g : Good r)
    (ht : 0 < t) (hk : (r.K:ℝ) ≤ t*B) (hv : ‖v‖ = 1) (m : Fin 4) :
    place o t (sites r v m) ∈ closedBall o B := by
  rw [mem_closedBall]
  exact (placed ht (sites_in g hv m)).trans ((div_le_iff₀ ht).mpr (by rwa [mul_comm]))

theorem disk_dichotomy (s : Supported P c R o ρ B F U V W)
    (h : Reference P c R o ρ F j v) (g : Good r)
    (ht : 0 < t) (hk : (r.K:ℝ) ≤ t*B) (hu : ‖u‖ = 1)
    (hi : F (c i) = d P o (c i) • u) (hsp : Spec r (M*⟪u,v⟫) (M * |det2 v u|) (t*d P o (c i)) (t*R i))
    (hn : t*d P o (c i) ≤ r.K → Hit r (M*⟪u,v⟫) (M * |det2 v u|) (t*d P o (c i)) (t*R i))
    (hf : Hit r (M*⟪u,v⟫) (M * |det2 v u|) r.K (r.K-(t*d P o (c i)-t*R i))) :
    ∃ a : Fin 4, place o t (sites r v a) ∈ geoDisk P (c i) (R i) := by
  have m := s.minimum
  have hB := s.clearance
  have hr := m.positive.le.trans (m.radii i)
  have hK := (div_le_iff₀ ht).mpr (show (r.K:ℝ) ≤ B*t by rwa [mul_comm])
  have hq (a : Fin 4) := inside_sites (o := o) g ht hk h.unit a
  rcases le_total (t*d P o (c i)) (r.K:ℝ) with he|he
  · obtain ⟨a,ha⟩ := hit_dist hu h.unit (mul_nonneg ht.le hr) (hn he)
    have hc : c i ∈ closedBall o B := by
      rw [mem_closedBall,dist_comm]
      apply (euclidean_le m.region m.origin (m.centers i)).trans
      exact le_of_mul_le_mul_left (he.trans hk) ht
    have cv := convex_closedBall o B
    have h1 : Visible P o (c i) := visible_iff.mpr
      ((cv.segment_subset (mem_closedBall_self (m.positive.trans hB.strict).le) hc).trans hB.inner)
    have h2 : Visible P (c i) (place o t (sites r v a)) :=
      visible_iff.mpr ((cv.segment_subset hc (hq a)).trans hB.inner)
    have eq := s.radial.direct (m.centers i) h1
    rw [hi] at eq
    refine ⟨a,(disk_iff m.region (m.centers i) hr).mpr ⟨hB.inner (hq a),?_⟩⟩
    have h' := rescale (o := o) ht ha
    rwa [eq,add_sub_cancel,← h2.eq_dist] at h'
  · have kpos : 0 < (r.K:ℝ)/t := div_pos (base_pos.trans_le g.hk) ht
    have le : (r.K:ℝ)/t ≤ d P o (c i) := (div_le_iff₀ ht).mpr (by rwa [mul_comm (d P o (c i))])
    have hin (b : ℝ) (hb : 0 ≤ b) (hl : b < (r.K:ℝ)/t) : o+b • u ∈ interior P := by
      apply hB.open_ball
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,hu,mul_one]
      exact hl.trans_le hK
    obtain ⟨a,ha⟩ := hit_dist hu h.unit (by linarith only [hsp.first,g.hk]) hf
    have hc : o + ((r.K:ℝ)/t) • u ∈ closedBall o B := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_pos kpos,hu,mul_one]
      exact hK
    have vis := visible_iff.mpr (((convex_closedBall o B).segment_subset hc (hq a)).trans hB.inner)
    refine ⟨a,s.radial.far_hit m.region m.origin (m.centers i) hi kpos le hin hr vis ?_⟩
    apply rescale ht
    rw [mul_div_cancel₀ _ ht.ne',mul_sub,mul_div_cancel₀ _ ht.ne',mul_sub]
    exact ha

theorem pierce_row (s : Supported P c R o ρ B F U V W) (h : Reference P c R o ρ F j v)
    {bs : List Box} (hcert : certified r bs = true) (ht : 0 < t) (he : t*ρ = M)
    (hk : (r.K:ℝ) ≤ t*B) (hl : (r.L:ℝ) ≤ ratio P o (c j) (R j) ρ)
    (hh : ratio P o (c j) (R j) ρ ≤ r.U) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 := by
  have g := good_of_valid ((Bool.and_eq_true _ _).mp hcert).1
  refine ⟨fun a => place o t (sites r v a),fun a =>
    s.clearance.inner (inside_sites (o := o) g ht hk h.unit a),?_⟩
  intro i
  obtain ⟨u,hu,hi⟩ := vector_direction s i
  have hsp := translated s h (show Range r _ from ⟨g,hl,hh⟩) ht he hu hi
  obtain ⟨hn,hf⟩ := grid_sound hcert hsp
  exact disk_dichotomy s h g ht hk hu hi hsp hn hf

#print axioms pierce_row
end Piercing.Grid


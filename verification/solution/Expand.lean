import TurnSign
import ShortPath
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o a b u v q e p : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {r s R B t l δ : ℝ}

theorem see {ρ : ℝ} (cl : Clearance P o ρ B) {x y : Plane} (hx : dist o x ≤ B) (hy : dist o y ≤ B) :
    Visible P x y := Simplified.chord cl.inner hx hy

theorem pieceOnRay (h : Piercing.Passage P o q e t) (hl : 0 ≤ l) (ht : l ≤ t) :
    o+l • e ∈ P ∧ d P (o+l • e) q = t-l := by
  have hi : l/t ∈ timeSet := ⟨div_nonneg hl h.pos.le,(div_le_one h.pos).mpr ht⟩
  have hz := (line_between o q hi).mem_segment
  have hv := visible_iff.mpr (((convex_segment o q).segment_subset hz
    (right_mem_segment ℝ o q)).trans (visible_iff.mp h.vis))
  have mem := h.vis hi
  rw [linePt,h.ray,smul_smul,div_mul_cancel₀ _ h.pos.ne'] at hv mem
  refine ⟨mem,?_⟩
  rw [hv.eq_dist,dist_comm,dist_eq_norm,← sub_sub, h.ray,← sub_smul,norm_smul,
    h.unit,mul_one,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]

theorem fill_step (G : Sweep P o a b u v r s F f)
    (hd : det2 u v ≠ 0) (hf : InFan u v p) (hl : ‖p‖ ≤ B)
    (hδ : 0 < δ) (fill : Filled P o u v B)
    (block : ∀ z : Plane, z ∈ P → Visible P o z → ‖z-o‖ ≤ R →
      Visible P (o+p) z → d P a z+d P b z ≤ d P a b+2*δ → False) :
    Filled P o u v (min R (B+δ)) := by
  intro x fx hx
  by_cases h0 : x = 0
  · exact fill _ fx (by rw [h0,norm_zero];exact (norm_nonneg _).trans hl)
  let j := NormedSpace.normalize x
  have hj : ‖j‖ = 1 := NormedSpace.norm_normalize h0
  have fan : InFan u v j := fx.smul (inv_nonneg.mpr (norm_nonneg _))
  have ej : ‖x‖ • j = x := NormedSpace.norm_smul_normalize x
  obtain ⟨z,hz,d',h',hv,eq,es⟩ := G.closed_crossing hd hj fan
  have h : Piercing.Passage P o z j d' := ⟨hz,hj,h',hv,eq⟩
  rcases le_or_gt ‖x‖ d' with le|le
  · simpa only [ej] using (pieceOnRay h (norm_nonneg _) le).1
  let y := min B d'
  have hy := le_min ((norm_nonneg _).trans hl) h'.le
  obtain ⟨hyP,hyZ⟩ := pieceOnRay h hy (min_le_right B d')
  have hd' : d'-y ≤ δ := by
    have hh := hx.trans (min_le_right _ _)
    unfold y
    rcases le_total B d' with l|l
    · rw [min_eq_left l];linarith
    rw [min_eq_right l]
    linarith
  have hf' := fan.smul hy
  have ey : ‖y • j‖ = y := by rw [norm_smul,hj,mul_one,Real.norm_eq_abs,abs_of_nonneg hy]
  have hle : ‖y • j‖ ≤ B := ey.trans_le (min_le_left _ _)
  have hR : y ≤ R := (min_le_right B d').trans (le.le.trans (hx.trans (min_le_left _ _)))
  exfalso
  have v0 : Visible P o (o+y • j) := by
    have f0 : InFan u v (0:Plane) := by simpa using hf.smul (le_refl (0:ℝ))
    simpa only [add_zero] using fill.see f0 hf' (by rw [norm_zero];exact (norm_nonneg _).trans hl) hle
  apply block _ hyP v0 (by rw [add_sub_cancel_left,ey];exact hR)
    (fill.see hf hf' hl hle)
  have h1 := d_triangle G.region G.left hz hyP
  have h2 := d_triangle G.region G.right hz hyP
  rw [d_symm P z] at h1 h2
  linarith only [h1,h2,hyZ,es,hd']

end Piercing.Long



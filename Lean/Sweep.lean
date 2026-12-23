import Contraction
import Normalize
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing

variable {P V : Set Plane} {o c b q u v e : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {r s t : ℝ}

def det2 (x y : Plane) : ℝ := x 0*y 1 - x 1*y 0

theorem parallel_of_zero (he : ‖e‖ = 1) (h : det2 e q = 0) :
    ∃ t : ℝ, q = t • e := by
  unfold det2 at h
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := by
      intro h1
      have hz : e = 0 := by apply PiLp.ext; intro j; fin_cases j <;> assumption
      simp [hz] at he
    rw [h0,zero_mul,zero_sub,neg_eq_zero] at h
    have hq := (mul_eq_zero.mp h).resolve_left h1
    refine ⟨q 1 / e 1,?_⟩
    apply PiLp.ext
    intro i
    rw [PiLp.smul_apply,smul_eq_mul]
    fin_cases i
    · change q 0 = q 1 / e 1 * e 0
      rw [h0,mul_zero,hq]
    · exact (div_mul_cancel₀ _ h1).symm
  refine ⟨q 0 / e 0,?_⟩
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply,smul_eq_mul]
  fin_cases i
  · exact (div_mul_cancel₀ _ h0).symm
  · change q 1 = q 0 / e 0 * e 1
    field_simp
    linarith

def Ordinary (V : Set Plane) (o e : Plane) :=
  ∀ w ∈ V, ∀ t : ℝ, 0 < t → w-o ≠ t • e

theorem Radial.ordinary_visible (hF : Radial P o F) (hp : SimpleRegion P)
    (hv : Corners P V) (ho : o ∈ P) (hq : q ∈ P) (h : Ordinary V o e)
    (ht : 0 < t) (he : F q = t • e) : Visible P o q := by
  by_contra hn
  obtain ⟨w,hw,hne,hvis,hd⟩ := through_vertex hp hv ho hq hn
  have hwm := frontier_subset_iff_isClosed.mpr hp.1.isClosed (hv.2.1 hw)
  have hpos : 0 < d P o q := by linarith [dist_pos.mpr hne.symm,d_nonneg P w q]
  have hstep : Step P o q w := ⟨hwm,hne,hvis,by rw [hvis.eq_dist];exact hd⟩
  rw [hF.along _ hq w hstep,unitDir,smul_smul] at he
  let k := d P o q * (dist o w)⁻¹
  have hk : 0 < k := mul_pos hpos (inv_pos.mpr (dist_pos.mpr hne.symm))
  apply h w hw (k⁻¹*t) (mul_pos (inv_pos.mpr hk) ht)
  change k • (w-o) = _ at he
  rw [← smul_smul,← he,inv_smul_smul₀ hk.ne']

theorem Radial.along_geodesic (hF : Radial P o F) (hp : SimpleRegion P)
    (ho : o ∈ P) (hf : Geodesic P c b f) :
    ContinuousOn (F ∘ f) timeSet := by
  have h : LipschitzOnWith ⟨d P c b,d_nonneg _ _ _⟩ (F ∘ f) timeSet := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha a' ha'
    exact (hF.nonexpansive hp ho (hf.inside ha) (hf.inside ha')).trans_eq
      (hf.proportional a ha a' ha')
  exact h.continuousOn

/-- Both u and v point towards their centers (the paper writes v = -x). -/
structure Sweep (P : Set Plane) (o c b u v : Plane) (r s : ℝ) (F : Plane → Plane)
    (f : ℝ → Plane) : Prop where
  region : SimpleRegion P
  base : o ∈ P
  left : c ∈ P
  right : b ∈ P
  radial : Radial P o F
  path : Geodesic P c b f
  unitU : ‖u‖ = 1
  unitV : ‖v‖ = 1
  dirU : F c = d P o c • u
  dirV : F b = d P o b • v
  meet : d P c b ≤ r+s
  positive : 0 < d P o c - r + (d P o b - s)

theorem Sweep.project (H : Sweep P o c b u v r s F f) {a : ℝ} (ha : a ∈ timeSet) :
    d P o c - r + (d P o b - s) ≤ ⟪u+v,F (f a)⟫ ∧
    d P c (f a) ≤ r - (d P o b - s) + ⟪v,F (f a)⟫ := by
  have h1 := H.radial.project H.region H.base H.left (H.path.inside ha) H.unitU H.dirU
  have h2 := H.radial.project H.region H.base H.right (H.path.inside ha) H.unitV H.dirV
  have he := H.path.split start_mem ha end_mem ha.1 ha.2
  rw [H.path.start,H.path.finish,d_symm P (f a) b] at he
  rw [inner_add_left]
  constructor <;> linarith [H.meet]

theorem Sweep.crossing (H : Sweep P o c b u v r s F f) (hv : Corners P V)
    (he : ‖e‖ = 1) (h : Ordinary V o e) (hside : 0 < ⟪u+v,e⟫)
    (hl : det2 e u ≤ 0) (hr : 0 ≤ det2 e v) :
    ∃ a ∈ timeSet, ∃ t : ℝ, 0 < t ∧ Visible P o (f a) ∧ f a - o = t • e ∧
      d P o c - r + (d P o b - s) ≤ t * ⟪u+v,e⟫ ∧
      d P c (f a) ≤ r - (d P o b - s) + t * ⟪v,e⟫ := by
  let g := fun a => det2 e (F (f a))
  have hg : ContinuousOn g timeSet :=
    (show Continuous (det2 e) by unfold det2; fun_prop).comp_continuousOn
      (H.radial.along_geodesic H.region H.base H.path)
  have scale (d : ℝ) (w : Plane) : det2 e (d • w) = d * det2 e w := by
    simp only [det2,PiLp.smul_apply,smul_eq_mul]
    ring
  have h0 : g 0 ≤ 0 := by
    unfold g
    rw [H.path.start,H.dirU,scale]
    exact mul_nonpos_of_nonneg_of_nonpos (d_nonneg _ _ _) hl
  have h1 : 0 ≤ g 1 := by
    unfold g
    rw [H.path.finish,H.dirV,scale]
    exact mul_nonneg (d_nonneg _ _ _) hr
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc zero_le_one hg (show 0 ∈ Icc (g 0) (g 1) from ⟨h0,h1⟩)
  obtain ⟨t,et⟩ := parallel_of_zero he ea
  obtain ⟨hL,hR⟩ := H.project ha
  rw [et,real_inner_smul_right] at hL hR
  have ht := pos_of_mul_pos_left (H.positive.trans_le hL) hside.le
  have vis := H.radial.ordinary_visible H.region hv H.base (H.path.inside ha) h ht et
  exact ⟨a,ha,t,ht,vis,(H.radial.direct (H.path.inside ha) vis).symm.trans et,hL,hR⟩

#print axioms Radial.ordinary_visible
#print axioms Sweep.project
#print axioms Sweep.crossing
end Piercing



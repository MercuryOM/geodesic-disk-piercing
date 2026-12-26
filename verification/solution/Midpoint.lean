import Clip
import Foundation
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing

def midRay (u v : Plane) := ‖u+v‖⁻¹ • (-(u+v))
def gapK (u v : Plane) := ‖u+v‖/2

variable {u v w : Plane}

theorem mid_unit (hn : u+v ≠ 0) : ‖midRay u v‖ = 1 := by
  rw [midRay,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hn)),
    norm_neg,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem mid_dot (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u+v ≠ 0) :
    -⟪u,midRay u v⟫ = gapK u v ∧ -⟪v,midRay u v⟫ = gapK u v := by
  have hh := norm_pos_iff.mpr hn
  have he := norm_add_sq_real u v
  rw [hu,hv] at he
  unfold midRay gapK
  rw [real_inner_smul_right,real_inner_smul_right,inner_neg_right,inner_neg_right,
    inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hu,hv,real_inner_comm u v]
  constructor <;> field_simp <;> linarith only [he]

private theorem middle_in {a b : ℝ} (hb : 0 < b) (h : b ≤ a)
    (e : -w = a • u + b • v) : InFan w u (midRay u v) := by
  have h0 : InFan w u (-(u+v)) := by
    refine ⟨1/b,(a-b)/b,by positivity,div_nonneg (sub_nonneg.mpr h) hb.le,?_⟩
    apply smul_right_injective Plane hb.ne'
    dsimp only
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hb.ne',mul_div_cancel₀ _ hb.ne',one_smul]
    have hw : w = -(a • u + b • v) := by rw [← e,neg_neg]
    rw [hw]
    module
  exact h0.smul (inv_nonneg.mpr (norm_nonneg _))

private theorem coeff_pos {a : ℝ} (ha : 0 ≤ a) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (e : -w = a • u) (h : w+u ≠ 0) : False := by
  have k := congrArg norm e
  rw [norm_neg,hw,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,hu,mul_one] at k
  rw [← k,one_smul] at e
  exact h (by rw [← e,add_neg_cancel])

theorem midpoint_choice (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hd : 0 < det2 u v) (hne : w+u ≠ 0) (hne' : w+v ≠ 0) (hf : InFan u v (-w)) :
    (det2 w u ≠ 0 ∧ InFan w u (midRay u v)) ∨
    (det2 w v ≠ 0 ∧ InFan w v (midRay u v)) := by
  obtain ⟨a,b,ha,hb,e⟩ := hf
  have ha' : 0 < a := ha.lt_of_ne (by
    intro h; rw [← h,zero_smul,zero_add] at e; exact coeff_pos hb hv hw e hne')
  have hb' : 0 < b := hb.lt_of_ne (by
    intro h; rw [← h,zero_smul,add_zero] at e; exact coeff_pos ha hu hw e hne)
  have ew : w = -(a • u + b • v) := by rw [← e,neg_neg]
  rcases le_total b a with h|h
  · refine Or.inl ⟨?_,middle_in hb' h e⟩
    rw [det_flip,ew]
    change -axis u _ ≠ 0
    rw [map_neg,neg_neg,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change a*det2 u u + b*det2 u v ≠ 0
    rw [det_same,mul_zero,zero_add]
    exact (mul_pos hb' hd).ne'
  refine Or.inr ⟨?_,?_⟩
  · rw [det_flip,ew]
    change -axis v _ ≠ 0
    rw [map_neg,neg_neg,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    change a*det2 v u + b*det2 v v ≠ 0
    rw [det_same,mul_zero,add_zero,det_flip v u]
    exact mul_ne_zero ha'.ne' (neg_ne_zero.mpr hd.ne')
  have hh : -w = b • v + a • u := by rw [add_comm,e]
  have k := middle_in ha' h hh
  simpa only [midRay,add_comm v u] using k

def GapPoint {ι : Type} (P : Set Plane) (c : ι → Plane) (R : ι → ℝ) (o : Plane)
    (F : Plane → Plane) (u v : Plane) :=
  ∃ p ∈ P, ∀ (i : ι) (w : Plane), 0 < d P o (c i) - R i → ‖w‖ = 1 →
    F (c i) = d P o (c i) • w → InFan u v (-w) → p ∈ geoDisk P (c i) (R i)

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ : ℝ} {F : Plane → Plane} {i j : ι}

theorem Contact.target_sweep (hj : Contact P c R o ρ F j v)
    (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hi : 0 < d P o (c i)-R i) (hw : ‖w‖ = 1) (ei : F (c i) = d P o (c i) • w) :
    ∃ f, Sweep P o (c i) (c j) w v (R i) (R j) F f := by
  obtain ⟨f,hf⟩ := exists_geodesic m.region (m.centers i) (m.centers j)
  exact ⟨f,m.region,m.origin,m.centers i,m.centers j,hF,hf,hw,hj.2.1,ei,hj.2.2,
    m.pairs i j,add_pos hi (m.positive.trans_eq hj.1.symm)⟩

theorem Minimum.midpoint (m : Minimum P c R o ρ) (hF : Radial P o F)
    (a : u ∈ activeSet P c R o ρ F) (b : v ∈ activeSet P c R o ρ F)
    (hd : 0 < det2 u v) (hk : 1/3 ≤ gapK u v) : GapPoint P c R o F u v := by
  have hn := (m.directions hF).nonopp _ a _ b
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨s,hs⟩ := clip_exists m.region m.origin (midRay u v) (show 0 ≤ 3*ρ by linarith [m.positive])
  obtain ⟨e1,e2⟩ := mid_dot hi.2.1 hj.2.1 hn
  refine ⟨o+s • midRay u v,by simpa using hs.visible end_mem,?_⟩
  intro k w h hw he hf
  obtain ⟨f,hf1⟩ := hi.target_sweep m hF h hw he
  obtain ⟨g,hf2⟩ := hj.target_sweep m hF h hw he
  have hr := m.positive.le.trans (m.radii k)
  have hz := m.bound k
  rw [d_symm] at hz
  rcases midpoint_choice hi.2.1 hj.2.1 hw hd hf1.not_antipodal hf2.not_antipodal hf with h'|h'
  · exact hf1.mid_hit m.positive hr hz hi.1 h'.1 (mid_unit hn) h'.2 (e1.symm ▸ hk) hs h
  exact hf2.mid_hit m.positive hr hz hj.1 h'.1 (mid_unit hn) h'.2 (e2.symm ▸ hk) hs h

#print axioms midpoint_choice
#print axioms Minimum.midpoint
end Piercing


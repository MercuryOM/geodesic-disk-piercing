import Body
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

variable {A : Room} {C : Target A} {b x : ℝ}
def Pt (C : Target A) (b x l : ℝ) :=
  (1-l) • (b • C.u) + l • ((2.5:ℝ) • rot C.u x)

theorem pt_norm (C : Target A) {l : ℝ} (hl : l ∈ timeSet) (hb : 0 ≤ b) (x : ℝ) :
    ‖Pt C b x l‖ ≤ (1-l)*b+l*2.5 := by
  have e := norm_add_le ((1-l) • (b • C.u)) (l • ((2.5:ℝ) • rot C.u x))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl.2),abs_of_nonneg hl.1,
    abs_of_nonneg hb,abs_of_pos (by norm_num : (0:ℝ)<2.5),C.hu,unit C.hu,mul_one] at e
  exact e

theorem via (hb : 2.5 ≤ b) (hd : b*A.ρ ≤ d A.P A.o C.c)
    (hpre : ∀ t : ℝ, 0 ≤ t → t < b → loc A (t • C.u) ∈ interior A.P)
    (hseg : ∀ l ∈ timeSet, loc A (Pt C b x l) ∈ A.P)
    (hnum : 6.25-C.z^2 ≤ 2*b*(2.5*co x-C.z)) : Hit C x := by
  have hb0 : 0 < b := by linarith
  have hi : ∀ t : ℝ, 0 ≤ t → t < b*A.ρ → A.o+t • C.u ∈ interior A.P := by
    intro t ht ht'
    have h := hpre (t/A.ρ) (div_nonneg ht A.pos.le) ((div_lt_iff₀ A.pos).mpr ht')
    rwa [loc_smul,div_mul_cancel₀ _ A.pos.ne'] at h
  have hv : Visible A.P (A.o+(b*A.ρ) • C.u) (site A C.u x) := by
    intro l hl
    rw [← loc_smul]
    have e : linePt (loc A (b • C.u)) (site A C.u x) l = loc A (Pt C b x l) := by
      unfold linePt site Pt loc
      module
    exact e.symm ▸ hseg l hl
  apply A.radial.far_hit A.hp A.ho C.mem C.dir (mul_pos hb0 A.pos) hd hi C.hr hv
  have e : ‖b • C.u - (2.5:ℝ) • rot C.u x‖^2 ≤ (b-C.z)^2 := by
    rw [norm_sub_sq_real,Grid.norm_axis C.hu,Grid.norm_axis (unit C.hu _),
      real_inner_smul_left,real_inner_smul_right,dot_rot C.hu]
    linarith
  have hle : ‖b • C.u - (2.5:ℝ) • rot C.u x‖ ≤ b-C.z := by nlinarith only [e,hb,C.le]
  rw [C.exc,← loc_smul,site,loc,loc,dist_add_left,dist_eq_norm,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos A.pos,← sub_mul,mul_comm (b-C.z)]
  exact mul_le_mul_of_nonneg_left hle A.pos.le

theorem Target.basic (C : Target A) : Both C (width C.z) := by
  intro x hx
  let d' := d A.P A.o C.c / A.ρ
  let b := min 4 d'
  have hd : 2.5*(1+C.z) ≤ d' := (le_div_iff₀ A.pos).mpr C.deep
  have hb : 2.5 ≤ b := le_min (by norm_num) (by linarith [C.hz])
  have hb' : b ≤ 4 := min_le_left _ _
  apply via hb ((le_div_iff₀ A.pos).mp (show b ≤ d' from min_le_right _ _))
  · intro t ht lt
    apply A.inside
    rw [norm_smul,C.hu,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]
    exact lt.trans_le hb'
  · intro l hl
    apply A.mem
    apply (pt_norm C hl (show 0 ≤ b by linarith) x).trans
    linarith [hl.1,mul_le_mul_of_nonneg_left hb' (sub_nonneg.mpr hl.2)]
  have hc := co_small hx ((width_spec C.hz C.le).2.2.trans (by norm_num))
  have he : 6.25-C.z^2 ≤ 2*b*(2.5*co (width C.z)-C.z) := width_num C.hz C.le hd
  linarith only [he,mul_le_mul_of_nonneg_left hc (show 0 ≤ b by linarith)]

end Piercing.Inside

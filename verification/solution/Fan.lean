import SupportArc
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing
variable {u v w x y : Plane}

def InFan (u v x : Plane) : Prop := ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • u + b • v

def Surround (u v w : Plane) : Prop := 0 < det2 u v ∧ 0 < det2 v w ∧ 0 < det2 w u

theorem det_flip (u v : Plane) : det2 u v = -det2 v u := by unfold det2; ring
@[simp] theorem det_same (u : Plane) : det2 u u = 0 := by unfold det2; ring

theorem det_mix (u v w : Plane) (a b : ℝ) :
    det2 u (a • v + b • w) = a * det2 u v + b * det2 u w := by
  change axis u _ = _
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rfl

theorem tri_id (u v w : Plane) :
    det2 u v • w + det2 v w • u + det2 w u • v = (0 : Plane) := by
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul,det2]
  constructor <;> ring

theorem fan_iff (h : 0 < det2 u v) :
    InFan u v x ↔ 0 ≤ det2 u x ∧ 0 ≤ det2 x v := by
  constructor
  · rintro ⟨a,b,ha,hb,rfl⟩
    rw [det_flip (a • u + b • v) v,det_mix,det_mix,det_same,det_same,det_flip v u]
    constructor <;> nlinarith
  rintro ⟨hx,hy⟩
  refine ⟨det2 x v / det2 u v,det2 u x / det2 u v,div_nonneg hy h.le,div_nonneg hx h.le,?_⟩
  apply smul_right_injective Plane h.ne'
  dsimp only
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne']
  have he := tri_id u v x
  rw [det_flip v x,det_flip x u,neg_smul,neg_smul] at he
  rw [← sub_eq_zero]
  convert he using 1
  module

theorem InFan.left (u v : Plane) : InFan u v u :=
  ⟨1,0,zero_le_one,le_rfl,by simp⟩
theorem InFan.right (u v : Plane) : InFan u v v :=
  ⟨0,1,le_rfl,zero_le_one,by simp⟩
theorem InFan.mix (hx : InFan u v x) (hy : InFan u v y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    InFan u v (a • x + b • y) := by
  obtain ⟨i,j,hi,hj,rfl⟩ := hx
  obtain ⟨k,l,hk,hl,rfl⟩ := hy
  exact ⟨a*i+b*k,a*j+b*l,by positivity,by positivity,by module⟩

theorem InFan.smul (hx : InFan u v x) {a : ℝ} (ha : 0 ≤ a) : InFan u v (a • x) := by
  simpa using hx.mix hx ha (le_refl (0:ℝ))

theorem InFan.nest (hx : InFan u v x) (hy : InFan u v y) {z : Plane}
    (hz : InFan x y z) : InFan u v z := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  exact hx.mix hy ha hb

theorem fan_positive (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u+v ≠ 0)
    (hx : InFan u v x) (hne : x ≠ 0) : 0 < ⟪u+v,x⟫ := by
  have h0 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  rw [norm_add_sq_real,hu,hv] at h0
  have h1 : 0 < ⟪u+v,u⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,hu,real_inner_comm u v]
    linarith
  have h2 : 0 < ⟪u+v,v⟫ := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,hv]
    linarith
  obtain ⟨a,b,ha,hb,rfl⟩ := hx
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  rcases ha.eq_or_lt with ha|ha
  · subst a
    have h : 0 < b := hb.lt_of_ne (by intro he; subst b; simp at hne)
    rw [zero_mul,zero_add]
    exact mul_pos h h2
  exact add_pos_of_pos_of_nonneg (mul_pos ha h1) (mul_nonneg hb h2.le)

theorem Surround.cover (h : Surround u v w) (x : Plane) :
    InFan u v x ∨ InFan v w x ∨ InFan w u x := by
  obtain ⟨a,b,c⟩ := h
  rw [fan_iff a,fan_iff b,fan_iff c,det_flip x v,det_flip x w,det_flip x u]
  have ht := congrArg (axis x) (tri_id u v w)
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul] at ht
  change det2 u v * det2 x w + det2 v w * det2 x u + det2 w u * det2 x v = 0 at ht
  rw [det_flip x w,det_flip x u,det_flip x v] at ht
  by_contra! hn
  by_cases hu : 0 ≤ det2 u x
  · have hv := neg_neg_iff_pos.mp (hn.1 hu)
    have hw := neg_neg_iff_pos.mp (hn.2.1 hv.le)
    have hu' := neg_neg_iff_pos.mp (hn.2.2 hw.le)
    exact (add_neg (add_neg (mul_neg_of_pos_of_neg a (neg_neg_of_pos hw))
      (mul_neg_of_pos_of_neg b (neg_neg_of_pos hu'))) (mul_neg_of_pos_of_neg c (neg_neg_of_pos hv))).ne ht
  · have hu' := lt_of_not_ge hu
    have hw : det2 w x < 0 := lt_of_not_ge (fun hw => (hn.2.2 hw).not_ge (neg_nonneg.mpr hu'.le))
    have hv : det2 v x < 0 := lt_of_not_ge (fun hv => (hn.2.1 hv).not_ge (neg_nonneg.mpr hw.le))
    exact (add_pos (add_pos (mul_pos a (neg_pos.mpr hw)) (mul_pos b (neg_pos.mpr hu')))
      (mul_pos c (neg_pos.mpr hv))).ne' ht

#print axioms Surround.cover
end Piercing


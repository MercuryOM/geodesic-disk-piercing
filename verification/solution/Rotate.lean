import Angles
open Real Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Inside
def rot (u : Plane) (x : ℝ) : Plane := co x • u + si x • Basis.turn u
variable {u v : Plane} {a b : ℝ}
theorem trig (x : ℝ) : co x ^ 2 + si x ^ 2 = 1 := cos_sq_add_sin_sq _
@[simp] theorem rot_zero (u : Plane) : rot u 0 = u := by simp [rot]
theorem unit (hu : ‖u‖ = 1) (x : ℝ) : ‖rot u x‖ = 1 := by
  have h := Basis.norm_pair hu (co x) (si x)
  change ‖rot u x‖^2 = _ at h
  rw [trig] at h
  nlinarith [norm_nonneg (rot u x)]
theorem dot_rot (hu : ‖u‖ = 1) (x : ℝ) : ⟪u,rot u x⟫ = co x := by
  rw [rot,inner_add_right,real_inner_smul_right,real_inner_smul_right,Basis.dot_turn,
    real_inner_self_eq_norm_sq,hu,det_same]
  ring
theorem det_rot (hu : ‖u‖ = 1) (x : ℝ) : det2 u (rot u x) = si x := by
  rw [← Basis.dot_turn,rot,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,Basis.norm_turn,hu,Basis.dot_turn,det_same]
  ring
theorem rot_add (u : Plane) (a b : ℝ) : rot (rot u a) b = rot u (a+b) := by
  have e : rad (a+b) = rad a + rad b := by unfold rad;ring
  apply PiLp.ext
  rw [Fin.forall_fin_two]
  simp [rot,Basis.turn,pt,co,si,e,cos_add,sin_add]; constructor <;> ring
theorem rot_half (u : Plane) (x : ℝ) : rot u (x+180) = -rot u x := by
  have e : rad (x+180) = rad x+π := by unfold rad;ring
  simp [rot,co,si,e,cos_add_pi,sin_add_pi]
  exact add_comm _ _
theorem rot_period (u : Plane) (x : ℝ) : rot u (x+360) = rot u x := by
  rw [show x+360=x+180+180 by ring,rot_half,rot_half,neg_neg]
theorem dot_rot2 (hu : ‖u‖ = 1) (a b : ℝ) : ⟪rot u a,rot u b⟫ = co (b-a) := by
  simpa only [rot_add,add_sub_cancel] using dot_rot (unit hu a) (b-a)
theorem det_rot2 (hu : ‖u‖ = 1) (a b : ℝ) : det2 (rot u a) (rot u b) = si (b-a) := by
  simpa only [rot_add,add_sub_cancel] using det_rot (unit hu a) (b-a)

theorem repr_angle (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ β : ℝ, -180 ≤ β ∧ β ≤ 180 ∧ v = rot u β := by
  let D := ⟪u,v⟫
  let S := det2 u v
  have e : S^2+D^2 = 1 := by
    unfold D S
    rw [real_inner_comm]
    exact unit_lagrange hv hu
  let x := arccos D / (π/180)
  have p : 0 < π/180 := by positivity
  have hx : rad x = arccos D := div_mul_cancel₀ _ p.ne'
  have h0 : 0 ≤ x := div_nonneg (arccos_nonneg D) p.le
  have h1 : x ≤ 180 := (div_le_iff₀ p).mpr (by linarith [arccos_le_pi D])
  have hcos : co x = D := by
    rw [co,hx,cos_arccos] <;> nlinarith [sq_nonneg S]
  have hsin : si x = |S| := by
    rw [si,hx,sin_arccos,← eq_sub_of_add_eq e,Real.sqrt_sq_eq_abs]
  have eq : v = D • u + S • Basis.turn u := by
    have w : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu];norm_num
    calc
      v = ⟪u,u⟫ • v := by rw [w,one_smul]
      _ = _ := by
        unfold D S
        rw [dot_xy,dot_xy]
        apply PiLp.ext
        rw [Fin.forall_fin_two]
        simp [det2,Basis.turn,pt]; constructor <;> ring
  rcases le_total 0 S with h|h
  · exact ⟨x,by linarith,h1,by rw [rot,hcos,hsin,abs_of_nonneg h];exact eq⟩
  exact ⟨-x,by linarith,by linarith,by rw [rot,co_neg,si_neg,hcos,hsin,abs_of_nonpos h,neg_neg];exact eq⟩

theorem signed_repr (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u+v ≠ 0) :
    ∃ ε q : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < q ∧ q ≤ 180 ∧ v = -rot u (ε*q) := by
  obtain ⟨β,l,h,e⟩ := repr_angle hu (v := -v) (by rwa [norm_neg])
  have ne : β ≠ 0 := by intro he;rw [he,rot_zero] at e;exact hn (by rw [← e,neg_add_cancel])
  rcases ne.lt_or_gt with a|a
  · exact ⟨-1,-β,Or.inr rfl,by linarith,by linarith,by rw [neg_one_mul,neg_neg,← e,neg_neg]⟩
  exact ⟨1,β,Or.inl rfl,a,h,by rw [one_mul,← e,neg_neg]⟩

end Piercing.Inside



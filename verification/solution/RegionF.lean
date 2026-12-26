import LabelsF
import ApplyA
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
def wing := Real.sqrt (21/25)
theorem wing_bounds : 0.916 ≤ wing ∧ wing ≤ 0.917 := by
  have h : wing^2 = 21/25 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ wing := Real.sqrt_nonneg _
  constructor <;> nlinarith

def Triangle (o m : Plane) (ρ k : ℝ) := {p : Plane |
    -k*⟪p-o,m⟫ ≤ ρ ∧ wing*⟪p-o,m⟫+0.4*|det2 m (p-o)| ≤ 6.3*ρ}

theorem triangle_convex (o m : Plane) (ρ k : ℝ) : Convex ℝ (Triangle o m ρ k) := by
  rintro x ⟨hx,ax⟩ y ⟨hy,ay⟩ a b ha hb sum
  have e : a • x+b • y-o = a • (x-o)+b • (y-o) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul]
  unfold Triangle
  simp only [mem_ofPred_eq,e,inner_add_left,real_inner_smul_left,det_mix]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      congrArg (fun z => z*ρ) sum]
  have t := abs_add_le (a*det2 m (x-o)) (b*det2 m (y-o))
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at t
  linarith only [t,mul_le_mul_of_nonneg_left ax ha,mul_le_mul_of_nonneg_left ay hb,
    congrArg (fun z => z*ρ) sum]

theorem triangle_ball {o m : Plane} {ρ k : ℝ} (hm : ‖m‖ = 1) (hp : 0 < ρ)
    (hk : 1/4 ≤ k) (kt : k < 1/3) :
    closedBall o (ρ*3) ⊆ Triangle o m ρ k := by
  intro p h
  rw [mem_closedBall,dist_eq_norm] at h
  let C : Chart := ⟨m,hm,1,by norm_num,ρ,hp⟩
  have e := C.norm (p-o)
  change ‖p-o‖^2 = ⟪p-o,m⟫^2 + (1*det2 m (p-o))^2 at e
  rw [one_mul] at e
  have x : |⟪p-o,m⟫| ≤ ρ*3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs];linarith only [e,sq_nonneg (det2 m (p-o)),pow_le_pow_left₀ (norm_nonneg _) h 2]
  have y : |det2 m (p-o)| ≤ ρ*3 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs];linarith only [e,sq_nonneg ⟪p-o,m⟫,pow_le_pow_left₀ (norm_nonneg _) h 2]
  have k0 : 0 ≤ k := by linarith
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ((neg_le_abs _).trans x) k0,
      mul_le_mul_of_nonneg_right kt.le hp.le]
  linarith only [mul_le_mul_of_nonneg_left ((le_abs_self _).trans x)
    (by linarith [wing_bounds.1] : 0 ≤ wing),y,mul_le_mul_of_nonneg_right wing_bounds.2 hp.le,hp]

namespace Chart
variable {C : Chart} {o : Plane} {k : ℝ}
theorem cut_F (hk : 1/4 ≤ k) (kt : k < 1/3) :
    C.CutBound bookF o (Triangle o C.e C.ρ k) := by
  intro u n b t z L hu ht ht' hx hy hl hz
  have xt : 0 ≤ X t := div_nonneg (by nlinarith) (by positivity)
  have yt : 0 ≤ Y t := by unfold Y;positivity
  have un := quarter_unit t
  have x1 : X t ≤ 1 := by nlinarith [sq_nonneg (Y t)]
  have y1 : Y t ≤ 1 := by nlinarith [sq_nonneg (X t)]
  have ab : |det2 C.e u| = Y t := by
    have a : |C.s| = 1 := by nlinarith only [sq_abs C.s,C.sign,abs_nonneg C.s]
    have e := congrArg abs hy
    rw [Yc,abs_mul,a,one_mul] at e
    cases b <;> simpa [signedY,signCoord,abs_of_nonneg yt] using e
  have loss : z ≤ 3 := by
    rcases hz with h|⟨rfl,h⟩
    · linarith
    cases b <;> norm_num [bookF,rowF,signedX,signedY,signCoord] at h <;>
      linarith only [xt,y1,h]
  have bounds : 1/16 ≤ L ∧ L ≤ 1/3 ∧ -k*C.Xc u ≤ L ∧
      wing*C.Xc u+0.4*Y t ≤ 6.3*L := by
    simp only [Layout.Allowed,bookF,rowF,ite_true] at hl
    rw [hx]
    cases n <;> norm_num [Layout.bK,Layout.coeff,signedX,signCoord] at hl ⊢
    all_goals
      obtain ⟨l,h⟩ := max_le_iff.mp (le_of_eq hl.symm)
      obtain ⟨m,z⟩ := max_le_iff.mp h
      refine ⟨l,?_,?_,?_⟩
      · rw [hl];norm_num [max_le_iff]; constructor <;> linarith
      · linarith only [m,mul_le_mul_of_nonneg_right hk xt,mul_le_mul_of_nonneg_right kt.le xt]
      · linarith only [z,mul_le_mul_of_nonneg_right wing_bounds.1 xt,
          mul_le_mul_of_nonneg_right wing_bounds.2 xt]
  obtain ⟨lo,hi,rear,front⟩ := bounds
  have lp : 0 < L := by linarith
  have dp := one_div_pos.mpr lp
  have d3 : 3 ≤ 1/L := (le_div_iff₀ lp).mpr (by linarith)
  refine ⟨1/L,dp,(div_le_iff₀ lp).mpr (by linarith),loss.trans d3,by simp,?_⟩
  unfold Triangle
  simp only [mem_ofPred_eq,add_sub_cancel_left,real_inner_smul_left]
  have e (a : ℝ) : det2 C.e (a • u) = a*det2 C.e u := by
    simp only [det2,PiLp.smul_apply,smul_eq_mul];ring
  rw [e,abs_mul,abs_of_pos (mul_pos C.pos dp),ab]
  change -k*(C.ρ*(1/L)*C.Xc u) ≤ C.ρ ∧ wing*(C.ρ*(1/L)*C.Xc u)+
    0.4*(C.ρ*(1/L)*Y t) ≤ 6.3*C.ρ
  have pos := C.pos
  constructor <;> field_simp <;> linarith only [rear,front]

#print axioms cut_F
end Chart
end Piercing.Simplified

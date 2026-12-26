import TableSpec
import SupportPlane
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified

structure Chart where
  e : Plane
  unit : ‖e‖ = 1
  s : ℝ
  sign : s^2 = 1
  ρ : ℝ
  pos : 0 < ρ

namespace Chart
variable (C : Chart)
def Xc (u : Plane) := ⟪u,C.e⟫
def Yc (u : Plane) := C.s*det2 C.e u
def chart (x y : ℝ) := x • C.e + (C.s*y) • pt (-(C.e 1)) (C.e 0)
def loc (x y : ℝ) := C.ρ • C.chart x y

theorem dot (u v : Plane) : ⟪u,v⟫ = C.Xc u*C.Xc v+C.Yc u*C.Yc v := by
  have eu : ⟪C.e,C.e⟫ = 1 := by rw [real_inner_self_eq_norm_sq,C.unit];norm_num
  have h : ⟪u,v⟫*⟪C.e,C.e⟫ = ⟪u,C.e⟫*⟪v,C.e⟫+det2 C.e u*det2 C.e v := by
    simp only [dot_xy,det2]
    ring
  rw [eu,mul_one] at h
  unfold Xc Yc
  linarith only [h,congrArg (fun t => t*det2 C.e u*det2 C.e v) C.sign]

theorem norm (u : Plane) : ‖u‖^2 = C.Xc u^2 + C.Yc u^2 := by
  rw [← real_inner_self_eq_norm_sq,C.dot]
  ring

theorem coord (x y : ℝ) : C.Xc (C.chart x y) = x ∧ C.Yc (C.chart x y) = y := by
  have h : C.e 0*C.e 0+C.e 1*C.e 1=1 := by
    rw [← dot_xy,real_inner_self_eq_norm_sq,C.unit];norm_num
  unfold chart Xc Yc
  rw [dot_xy,det2]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  change (x*C.e 0+C.s*y*(-C.e 1))*C.e 0+(x*C.e 1+C.s*y*C.e 0)*C.e 1=x ∧
    C.s*(C.e 0*(x*C.e 1+C.s*y*C.e 0)-C.e 1*(x*C.e 0+C.s*y*(-C.e 1)))=y
  constructor
  · linarith only [congrArg (fun t => x*t) h]
  linarith only [congrArg (fun t => C.s^2*y*t) h,congrArg (fun t => y*t) C.sign]

theorem local_norm (x y : ℝ) : ‖C.chart x y‖ = len x y := by
  have h := C.norm (C.chart x y)
  rw [(C.coord _ _).1,(C.coord _ _).2] at h
  unfold len
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem chart_sub (x y a b : ℝ) :
    C.chart x y-C.chart a b = C.chart (x-a) (y-b) := by unfold chart;module

theorem inv (u : Plane) : C.chart (C.Xc u) (C.Yc u) = u := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have h := C.norm (C.chart (C.Xc u) (C.Yc u)-u)
  have a : C.Xc (C.chart (C.Xc u) (C.Yc u)-u) = 0 := by
    unfold Xc
    rw [inner_sub_left,sub_eq_zero]
    exact (C.coord _ _).1
  have b : C.Yc (C.chart (C.Xc u) (C.Yc u)-u) = 0 := by
    have id (v : Plane) : C.Yc (v-u) = C.Yc v-C.Yc u := by
      simp only [Yc,det2,PiLp.sub_apply];ring
    rw [id,(C.coord _ _).2,sub_self]
  rw [a,b] at h
  nlinarith

theorem scaled (t x y : ℝ) : C.chart (t*x) (t*y) = t • C.chart x y := by
  unfold chart;module
theorem loc_norm (x y : ℝ) : ‖C.loc x y‖ = C.ρ*len x y := by
  rw [loc,norm_smul,Real.norm_eq_abs,abs_of_pos C.pos,C.local_norm]
theorem loc_dot (u : Plane) (x y : ℝ) :
    ⟪u,C.loc x y⟫ = C.ρ*(C.Xc u*x+C.Yc u*y) := by
  rw [loc,real_inner_smul_right,C.dot,(C.coord _ _).1,(C.coord _ _).2]
theorem loc_dist (x y a b : ℝ) :
    dist (C.loc x y) (C.loc a b) = C.ρ*len (x-a) (y-b) := by
  rw [dist_eq_norm,loc,loc,← smul_sub,chart_sub]
  exact C.loc_norm _ _
theorem onto (u : Plane) : ∃ x y, C.loc x y = u := by
  refine ⟨C.ρ⁻¹*C.Xc u,C.ρ⁻¹*C.Yc u,?_⟩
  rw [loc,scaled,inv,smul_inv_smul₀ C.pos.ne']

def sites (p : Four) (i : Fin 4) := C.loc (p i).1 (p i).2
theorem distance (p : Four) (i : Fin 4) (x y : ℝ) :
    dist (C.loc x y) (C.sites p i) ^ 2 = C.ρ^2*edgeSq p x y i := by
  rw [sites,loc_dist,mul_pow,len_sq]
  rfl

theorem quarter {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (unit : x^2+y^2 = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ X t = x ∧ Y t = y := by
  have a : 0 < 1+x := by linarith
  have y1 : y ≤ 1 := by nlinarith [sq_nonneg x]
  refine ⟨y/(1+x),div_nonneg hy a.le,(div_le_one a).mpr (by linarith),?_,?_⟩
  · unfold X
    field_simp
    linarith only [unit,congrArg (fun z => z*x) unit]
  unfold Y
  field_simp
  linarith only [congrArg (fun z => z*y) unit]

theorem signed (x : ℝ) : ∃ b : Bool, signCoord b |x| = x := by
  rcases le_total x 0 with h|h
  · exact ⟨true,by simp [signCoord,abs_of_nonpos h]⟩
  exact ⟨false,by simp [signCoord,abs_of_nonneg h]⟩

theorem directions (u : Plane) (hu : ‖u‖ = 1) :
    ∃ n b t, 0 ≤ t ∧ t ≤ 1 ∧ C.Xc u = signedX n t ∧ C.Yc u = signedY b t := by
  obtain ⟨t,ht,le,ex,ey⟩ := quarter (abs_nonneg (C.Xc u)) (abs_nonneg (C.Yc u))
    (by rw [sq_abs,sq_abs,← C.norm,hu];norm_num)
  obtain ⟨n,hn⟩ := signed (C.Xc u)
  obtain ⟨b,hb⟩ := signed (C.Yc u)
  exact ⟨n,b,t,ht,le,by rw [signedX,ex,hn],by rw [signedY,ey,hb]⟩

#print axioms directions
#print axioms distance
end Chart
end Piercing.Simplified

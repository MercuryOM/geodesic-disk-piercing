import PruneLimit
import RightFront
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}

structure Probe (P : Set Plane) (o a p n : Plane) (M : Plane → Plane) (r : ℝ) : Prop where
  mem : o+p ∈ P
  radial : Radial P (o+p) M
  unit : ‖n‖ = 1
  image : M a = d P (o+p) a • n
  miss : r < d P (o+p) a

theorem Probe.limit (g : Probe P o a p n M r) (G : Sweep P o a b u v r s F f)
    (cl : Clearance P o ρ B) (bp : 0 < B) (size : ‖p‖ ≤ B)
    (hs : d P o b-s = ρ) (hj : ‖j‖ = 1) (fan : Between u v j) (lim : Limit P o j B ρ) :
    ρ+⟪n,p⟫ < max 0 (B*⟪n+v,j⟫) := by
  obtain ⟨A,op,atj,inside⟩ := fan.open_part bp o
  have ne : det2 u v ≠ 0 := by
    rcases fan with w|w
    · exact w.1.ne'
    rw [det_flip];exact neg_ne_zero.mpr w.1.ne'
  let T := {z : Plane | d P (o+p) a-r+ρ+⟪n,p⟫ ≤
    max 0 ⟪n+v,z-o⟫+2*(dist o z-B)}
  have closed : IsClosed T := isClosed_le continuous_const (by fun_prop)
  have h : o+B • j ∈ T := by
    apply closure_minimal _ closed (op.inter_closure ⟨atj,lim⟩)
    rintro z ⟨ha,cut,lo,_⟩
    have nz := Ne.symm (dist_pos.mp (bp.trans lo))
    have hz := norm_unit nz
    obtain ⟨w,hw,k,hk,hv,eq,es⟩ := G.closed_crossing ne hz (inside z ha)
    have d0 := cut k hk (by rw [← eq,add_sub_cancel];exact hv)
    let y := min B k
    have yp := le_min bp.le hk.le
    obtain ⟨hm,hy⟩ := Long.pieceOnRay (show Passage P o w (unitDir o z) k from
      ⟨hw,hz,hk,hv,eq⟩) yp (min_le_right B k)
    have ly : k-y ≤ dist o z-B := by
      unfold y;rcases le_total B k with x|x
      · rw [min_eq_left x];linarith
      rw [min_eq_right x];linarith
    have yr := (Long.raydist (o := o) hz yp).trans_le (min_le_left B k)
    have vis := Long.see cl (show dist o (o+p) ≤ B by
      rw [dist_comm,dist_eq_norm,add_sub_cancel_left];exact size) yr
    have vo := Long.see cl (show dist o o ≤ B by rw [dist_self];exact bp.le) yr
    have left := g.radial.project G.region g.mem G.left hm g.unit g.image
    have right := G.radial.project G.region G.base G.right hm G.unitV G.dirV
    rw [g.radial.direct hm vis,add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right] at left
    rw [G.radial.direct hm vo,add_sub_cancel_left,real_inner_smul_right] at right
    have h1 := d_triangle G.region G.left hw hm
    have h2 := d_triangle G.region G.right hw hm
    rw [d_symm P w] at h1 h2
    have t : y*⟪n+v,unitDir o z⟫ ≤ max 0 ⟪n+v,z-o⟫ := by
      rcases le_total 0 ⟪n+v,unitDir o z⟫ with q|q
      · apply le_max_of_le_right
        rw [← dir_mul nz,real_inner_smul_right]
        exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans d0) q
      exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos yp q)
    rw [inner_add_left n v (unitDir o z)] at t
    change d P (o+p) a-r+ρ+⟪n,p⟫ ≤ _
    unfold y at *
    linarith only [h1,h2,hy,es,G.meet,hs,t,left,right,ly]
  change d P (o+p) a-r+ρ+⟪n,p⟫ ≤ max 0 ⟪n+v,o+B • j-o⟫+2*(dist o (o+B • j)-B) at h
  rw [add_sub_cancel_left,real_inner_smul_right,Long.raydist hj bp.le] at h
  linarith only [h,g.miss]

#print axioms Probe.limit
end Piercing.Right

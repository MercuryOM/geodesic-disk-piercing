import LocalSpec
import SideStop
import LongPath
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
open Piercing.Right
variable {P : Set Plane} {o m v j a b u e q : Plane} {F : Plane → Plane} {f : ℝ → Plane}
  {σ B ρ k r s t h R D l x y V W H S C : ℝ}

theorem dist_scaled (hm : ‖m‖ = 1) (sg : |σ| = 1)
    (xe : l*X m e = x) (ye : l*Y m σ e = y) (p : 0 < ρ) (t h : ℝ) :
    dist ((t*(l*ρ)) • e) ((h*ρ) • j) =
    Real.sqrt ((t*x-h*X m j)^2+(t*y-h*Y m σ j)^2)*ρ := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,dot hm sg,mul_pow (Real.sqrt _),
    Real.sq_sqrt (by positivity),← xe,← ye]
  simp only [X,Y,inner_sub_left,real_inner_smul_left,
    det2,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  ring

theorem short_scaled (G : Sweep P o a b u v r s F f) (cl : Clearance P o ρ B)
    (p : 0 < ρ) (miss : 0 < d P o a-r) (lp : 1 < l) (lb : l*ρ ≤ B)
    (pass : Passage P o q e (t*(l*ρ))) (tp : 0 < t) (tu : t ≤ 1)
    (dp : 1 ≤ D) (dr : D*ρ ≤ r) (db : D*ρ ≤ B)
    {M : ℝ} (mp : 0 ≤ M) (margin : d P a q-r ≤ -M*ρ)
    (bud : l^2*t*(1-t) ≤ M*(2*D-M)) : o+(l*ρ) • e ∈ geoDisk P a r := by
  have len : dist o (o+(l*ρ) • e) = l*ρ := by
    rw [ray_dist _ _ (mul_pos (by linarith) p).le,pass.unit,mul_one]
  apply short_path G.region G.base G.left pass.mem cl.inner G.radial (len.trans_le lb)
    (t:=t) _ tp tu (sub_pos.mp miss) (mul_pos (by linarith) p) dr db (mul_nonneg mp p.le)
  · linarith only [margin]
  · rw [len];linarith only [mul_le_mul_of_nonneg_right bud (sq_nonneg ρ)]
  rw [pass.image G.radial,add_sub_cancel_left,smul_smul]

theorem long_scaled (G : Sweep P o a b u v r s F f) (cl : Clearance P o ρ B)
    (p : 0 < ρ) (hr : 0 ≤ r) (loss : d P o a-r ≤ ρ) (lp : 1 < l) (lb : l*ρ ≤ B)
    (pass : Passage P o q e (t*(l*ρ))) (tt : 1 ≤ t)
    (margin : d P a q-r ≤ (1-t)*ρ) : o+(l*ρ) • e ∈ geoDisk P a r := by
  have len : ‖(l*ρ) • e‖ = l*ρ := by
    rw [norm_smul,Real.norm_of_nonneg (mul_pos (by linarith) p).le,pass.unit,mul_one]
  apply long_path G.region G.base G.left pass.mem cl.inner G.radial (len.trans_le lb)
    (by rw [len];exact mul_pos (by linarith) p) _ tt hr _ margin
  · rw [pass.image G.radial,smul_smul]
  rw [d_symm];exact loss

theorem flat_budget (le : l^2 ≤ 4*(2*D-1)) (t : ℝ) :
    l^2*t*(1-t) ≤ 1*(2*D-1) := by
  linarith only [le,sq_nonneg (l*(t-1/2))]

theorem thin_budget (le : l^2 ≤ 2) (tp : 0 < t) (tu : t ≤ 1) :
    l^2*t*(1-t) ≤ (1-t)*(2*1-(1-t)) := by
  linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg tp.le (sub_nonneg.mpr tu)),sq_nonneg (1-t)]

theorem direct_cost (G : Sweep P o a b u v r s F f)
    (pass : Passage P o q e (t*(l*ρ))) (eq : d P a q+d P b q = d P a b)
    (hs : d P o b-s = ρ) :
    d P a q-r ≤ (t*(l*⟪v,e⟫)-1)*ρ := by
  have h := G.radial.project G.region G.base G.right pass.mem G.unitV G.dirV
  rw [pass.image G.radial,real_inner_smul_right] at h
  linarith only [eq,hs,h,G.meet]

#print axioms short_scaled
#print axioms long_scaled
end Piercing.Simplified

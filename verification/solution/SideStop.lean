import LocalFrame
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {P : Set Plane} {o a b u v j e q m : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {ρ B r s t σ k : ℝ}

theorem Frame.stop (hf : Frame P o m v j σ B ρ k) (G : Sweep P o a b u v r s F f)
    (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (hp : 0 < B) (de : 0 < σ*det2 v e) (dj : 0 < σ*det2 j e) :
    Prune.Stop e v j B t (d P b q-d P o b) := by
  let A := {p : Plane | 0 < σ*det2 (p-o) e}
  have op : IsOpen A := by
    unfold A det2
    exact isOpen_lt continuous_const (by fun_prop)
  have atj : o+B • j ∈ A := by
    change 0 < σ*det2 (o+B • j-o) e
    rw [add_sub_cancel_left,det_smul_l,mul_left_comm]
    exact mul_pos hp dj
  have ne : det2 e v ≠ 0 := by
    rw [det_flip]
    exact neg_ne_zero.mpr (right_ne_zero_of_mul de.ne')
  let K : Set (Plane × ℝ) := closedBall o (4*ρ) ×ˢ Icc 0 1
  let T := {p : Plane × ℝ | dist (t • e) (p.2 • (p.1-o)) - ⟪v,p.2 • (p.1-o)⟫ ≤ d P b q-d P o b}
  have cl : IsClosed (Prod.fst '' (K ∩ T)) := by
    have ck : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
    have ct : IsClosed T := isClosed_le (by fun_prop) continuous_const
    exact ((ck.inter_right ct).image continuous_fst).isClosed
  have goal : o+B • j ∈ Prod.fst '' (K ∩ T) := by
    apply closure_minimal _ cl (op.inter_closure ⟨atj,hf.lim⟩)
    rintro p ⟨pa,ray,lo,hi,side,_⟩
    have pd := hp.trans lo
    have n := Ne.symm (dist_pos.mp pd)
    obtain ⟨z,k,hz,split⟩ := G.after h eq (norm_unit n) ((fan_oriented hf.sign de side.le (le_of_lt pa)).swap.smul (inv_nonneg.mpr dist_nonneg)) (.inr ne)
    have le := ray k hz.pos (by rw [← hz.ray,add_sub_cancel];exact hz.vis)
    have f1 := G.radial.nonexpansive G.region G.base h.mem hz.mem
    have f2 := G.radial.project G.region G.base G.right hz.mem G.unitV G.dirV
    rw [h.image G.radial,hz.image G.radial] at f1
    rw [hz.image G.radial] at f2
    refine ⟨(p,k/dist o p),⟨⟨?_,div_nonneg hz.pos.le pd.le,(div_le_one pd).mpr le⟩,?_⟩,rfl⟩
    · rw [mem_closedBall,dist_comm];exact hi.le
    change dist (t • e) ((k/dist o p) • (p-o)) - ⟪v,(k/dist o p) • (p-o)⟫ ≤ _
    rw [← dir_mul n,smul_smul,div_mul_cancel₀ _ pd.ne']
    linarith only [split,f1,f2]
  obtain ⟨⟨p,l⟩,⟨⟨_,lp,lu⟩,le⟩,hx⟩ := goal
  change p = o+B • j at hx
  change dist (t • e) (l • (p-o)) - ⟪v,l • (p-o)⟫ ≤ _ at le
  rw [hx,add_sub_cancel_left,smul_smul,real_inner_smul_right] at le
  exact ⟨l*B,mul_nonneg lp hp.le,mul_le_of_le_one_left hp.le lu,le⟩

#print axioms Frame.stop
end Piercing.Simplified

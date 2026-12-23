import PruneRate
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Prune
variable {P : Set Plane} {o a b u v j e q : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {ρ B r s t : ℝ}

def Limit (P : Set Plane) (o j : Plane) (B ρ : ℝ) :=
  o+B • j ∈ closure {p : Plane | CutRay P o (unitDir o p) (dist o p) ∧
    B < dist o p ∧ dist o p < 4*ρ}

def Between (e v j : Plane) :=
  (0 < det2 e v ∧ 0 < det2 e j ∧ 0 < det2 j v) ∨
  (0 < det2 v e ∧ 0 < det2 v j ∧ 0 < det2 j e)

theorem Between.open_part (h : Between e v j) (hp : 0 < B) (o : Plane) :
    ∃ A : Set Plane, IsOpen A ∧ o+B • j ∈ A ∧ ∀ p ∈ A, InFan e v (unitDir o p) := by
  have aux {e v : Plane} (d : 0 < det2 e v) (l : 0 < det2 e j) (r : 0 < det2 j v) :
      ∃ A : Set Plane, IsOpen A ∧ o+B • j ∈ A ∧ ∀ p ∈ A, InFan e v (unitDir o p) := by
    refine ⟨{p : Plane | 0 < det2 e (p-o) ∧ 0 < det2 (p-o) v},?_,?_,?_⟩
    · unfold det2
      rw [ofPred_and]
      exact (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt continuous_const (by fun_prop))
    · change 0 < det2 e (o+B • j-o) ∧ 0 < det2 (o+B • j-o) v
      rw [add_sub_cancel_left,det_flip e,det_smul_l,det_flip j e,det_smul_l,mul_neg,neg_neg]
      exact ⟨mul_pos hp l,mul_pos hp r⟩
    intro p hl
    exact ((fan_iff d).mpr ⟨hl.1.le,hl.2.le⟩).smul (inv_nonneg.mpr dist_nonneg)
  rcases h with ⟨d,l,r⟩|⟨d,l,r⟩
  · exact aux d l r
  obtain ⟨A,g,h,f⟩ := aux d l r
  exact ⟨A,g,h,fun p hp => (f p hp).swap⟩

def Stop (e v j : Plane) (B t E : ℝ) :=
  ∃ k : ℝ, 0 ≤ k ∧ k ≤ B ∧ dist (t • e) (k • j) - k*⟪v,j⟫ ≤ E

theorem limit_stop (G : Sweep P o a b u v r s F f)
    (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (hp : 0 < B) (fan : Between e v j) (cut : Limit P o j B ρ) :
    Stop e v j B t (d P b q-d P o b) := by
  obtain ⟨A,op,atj,inside⟩ := fan.open_part hp o
  have ne : det2 e v ≠ 0 := by
    rcases fan with g|g
    · exact g.1.ne'
    rw [det_flip];exact neg_ne_zero.mpr g.1.ne'
  let K : Set (Plane × ℝ) := closedBall o (4*ρ) ×ˢ Icc 0 1
  let T := {p : Plane × ℝ | dist (t • e) (p.2 • (p.1-o)) - ⟪v,p.2 • (p.1-o)⟫ ≤ d P b q-d P o b}
  have cl : IsClosed (Prod.fst '' (K ∩ T)) := by
    have ck : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
    have ct : IsClosed T := isClosed_le (by fun_prop) continuous_const
    exact ((ck.inter_right ct).image continuous_fst).isClosed
  have goal : o+B • j ∈ Prod.fst '' (K ∩ T) := by
    apply closure_minimal _ cl (op.inter_closure ⟨atj,cut⟩)
    rintro p ⟨pa,ray,lo,hi⟩
    have pd := hp.trans lo
    have n := Ne.symm (dist_pos.mp pd)
    obtain ⟨z,k,hz,split⟩ := G.after h eq (norm_unit n) (inside p pa) (.inr ne)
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

#print axioms limit_stop
end Piercing.Prune

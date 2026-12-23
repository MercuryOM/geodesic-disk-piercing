import RightOffer
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}
variable {g : Plane} {i' : ι}

theorem hit (last : Last P A radii o ρ B F u w x i y k a h j R C S)
    (d0 : Frame m v j σ C S) (p : Shot m v j e n σ R C S l c U)
    (mem : Long.Member P A radii o F u w z g) (contact : Contact P A radii o ρ F i' (-m))
    (hd : det2 g (-m) ≠ 0) (fan : InFan g (-m) e) :
    o+(l*ρ) • e ∈ geoDisk P (A z) (radii z) := by
  have supp := last.hard.supported
  have mn := supp.minimum
  have hp := mn.positive
  have hr := hp.le.trans (mn.radii z)
  have hb : l*ρ ≤ B := last.scale ▸ mul_le_mul_of_nonneg_right p.inside hp.le
  obtain ⟨f,G⟩ := contact.target_sweep mn supp.radial mem.1 mem.2.1 mem.2.2.1
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := G.closed_crossing hd p.unitE fan
  have pass : Passage P o q e t := ⟨hq,p.unitE,ht,hv,eq⟩
  have bound : d P (A z) q ≤ radii z-ρ-c*t := by
    have pr := G.radial.project G.region G.base G.right hq G.unitV G.dirV
    rw [pass.image G.radial,real_inner_smul_right,inner_neg_left,real_inner_comm e m] at pr
    have ph := p.x
    unfold X at ph
    rw [ph] at pr
    linarith only [contact.1,G.meet,heq,pr]
  rcases le_or_gt t (l*ρ) with b|b
  · rcases p.small with sh|⟨eq',tall⟩
    · apply small G supp.clearance hp hr mem.1 pass b hb p.east bound
      linarith only [mul_le_mul_of_nonneg_right sh hp.le]
    apply Prune.upright_hit last tall mem pass b
    linarith only [bound,congrArg (fun y => y*t) eq']
  have top := mn.bound z
  rw [d_symm] at top
  refine hit_large G supp.clearance hp hr contact.1 mem.1 top d0.axis d0.sign d0.ray
    (Prune.limit_of_last last) ?_ ?_ p.unitE fan ?_ ?_ ?_ p.len hb last.scale ?_ pass b ?_
  · rw [d0.cos];exact d0.cp.le
  · rw [d0.sin];exact d0.sp
  · rw [p.x];exact p.east
  · rw [p.y];exact p.north
  · rw [p.x,p.y,d0.cos,d0.sin];exact p.ord.le
  · rw [p.x,p.y,d0.cos,d0.sin];exact p.aim
  rw [p.x];exact bound

theorem Pair.active (pair : Pair u w m v σ) (supp : Supported P A radii o ρ B F u w x) :
    -m ∈ activeSet P A radii o ρ F ∧ v ∈ activeSet P A radii o ρ F := by
  rcases pair with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact ⟨supp.first,supp.second⟩
  exact ⟨supp.second,supp.first⟩

theorem Pair.fan (pair : Pair u w m v σ) : InFan u w g ↔ InFan (-m) v g := by
  rcases pair with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
  · exact Iff.rfl
  exact ⟨InFan.swap,InFan.swap⟩

theorem select (last : Last P A radii o ρ B F u w x i y k a h j R C S)
    (pair : Pair u w m v σ) (d0 : Frame m v j σ C S) (p : Shot m v j e n σ R C S l c U) :
    ∃ z g, Long.Member P A radii o F u w z g ∧
      det2 g v ≠ 0 ∧ InFan g v e ∧ o+(l*ρ) • e ∉ geoDisk P (A z) (radii z) := by
  have supp := last.hard.supported
  have mn := supp.minimum
  have hp := mn.positive
  have hb : l*ρ ≤ B := last.scale ▸ mul_le_mul_of_nonneg_right p.inside hp.le
  have inside : o+(l*ρ) • e ∈ P := supp.clearance.inner (by
    rw [mem_closedBall,dist_comm,Long.raydist p.unitE (mul_pos p.len hp).le];exact hb)
  have fail : ¬ ∀ z g, Long.Member P A radii o F u w z g →
      o+(l*ρ) • e ∈ geoDisk P (A z) (radii z) :=
    fun ok => last.hard.failed ⟨_,inside,fun i g a b c d => ok i g ⟨a,b,c,d⟩⟩
  push Not at fail
  obtain ⟨z,g,memb,miss⟩ := fail
  obtain ⟨i1,c1⟩ := supp.first
  obtain ⟨i2,c2⟩ := supp.second
  obtain ⟨_,G⟩ := c1.target_sweep mn supp.radial memb.1 memb.2.1 memb.2.2.1
  obtain ⟨_,H⟩ := c2.target_sweep mn supp.radial memb.1 memb.2.1 memb.2.2.1
  have choice := guarded_choice c1.2.1 c2.2.1 memb.2.1 supp.surrounds.1
    G.not_antipodal H.not_antipodal memb.2.2.2 (pair.fan.mpr p.fan)
  have alt : (det2 g (-m) ≠ 0 ∧ InFan g (-m) e) ∨ (det2 g v ≠ 0 ∧ InFan g v e) := by
    rcases pair with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_⟩
    · exact choice
    exact choice.symm
  rcases alt with ⟨d,f⟩|⟨d,f⟩
  · obtain ⟨b,contact⟩ := (pair.active supp).1
    exact (miss (hit last d0 p memb contact d f)).elim
  exact ⟨z,g,memb,d,f,miss⟩

#print axioms hit
#print axioms select
end Piercing.Right

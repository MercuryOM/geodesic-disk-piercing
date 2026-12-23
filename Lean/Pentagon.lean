import Notch
open Set
noncomputable section
namespace Piercing.Notch
set_option maxHeartbeats 2000000

def fence : Polygon Plane 5 := ⟨![pt (-20000365) (-20000000),pt 20000000 (-20000000),
  pt 20000000 20000000,pt (-20000365) 20000000,pt (-365) 0]⟩

def side (i : Fin 5) (t : ℝ) : Plane :=
  ![pt (40000365*t-20000365) (-20000000),pt 20000000 (40000000*t-20000000),
    pt (20000000-40000365*t) 20000000,pt (20000000*t-20000365) (20000000-20000000*t),
    pt (-365-20000000*t) (-20000000*t)] i

theorem edge (i : Fin 5) (t : ℝ) : fence.edgePath ℝ i t = side i t := by
  rw [Polygon.edgePath,AffineMap.lineMap_apply_module']
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [fence,side,pt] <;> ring

theorem simple (i j : Fin 5) (t z : ℝ) (ht : t ∈ Ico (0:ℝ) 1)
    (hz : z ∈ Ico (0:ℝ) 1) (he : fence.edgePath ℝ i t = fence.edgePath ℝ j z) :
    i = j ∧ t = z := by
  rw [edge,edge] at he
  have x := congrArg (fun p : Plane => p 0) he
  have y := congrArg (fun p : Plane => p 1) he
  obtain ⟨t0,t1⟩ := ht
  obtain ⟨z0,z1⟩ := hz
  fin_cases i <;> fin_cases j <;> norm_num [side,pt] at x y <;> norm_num <;> linarith

theorem border (p : Plane) : p ∈ frontier P ↔
    (p 1 = -20000000 ∧ -20000365 ≤ p 0 ∧ p 0 ≤ 20000000) ∨
    (p 0 = 20000000 ∧ -20000000 ≤ p 1 ∧ p 1 ≤ 20000000) ∨
    (p 1 = 20000000 ∧ -20000365 ≤ p 0 ∧ p 0 ≤ 20000000) ∨
    (p 0+p 1 = -365 ∧ 0 ≤ p 1 ∧ p 1 ≤ 20000000) ∨
    (p 0-p 1 = -365 ∧ -20000000 ≤ p 1 ∧ p 1 ≤ 0) := by
  rw [frontier,closed.closure_eq,inner]
  simp only [mem_sdiff,P,Core,mem_ofPred_eq]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,e⟩
    have xl : -20000365 ≤ p 0 := by rcases d with h|h <;> linarith
    rcases b.eq_or_lt with b|b
    · exact .inl ⟨b.symm,xl,a⟩
    right
    rcases a.eq_or_lt with a|a
    · exact .inl ⟨a,b.le,c⟩
    right
    rcases c.eq_or_lt with c|c
    · exact .inl ⟨c,xl,a.le⟩
    right
    have l : p 0+p 1 ≤ -365 := le_of_not_gt (fun h => e ⟨a,b,c,.inl h⟩)
    have r : p 0-p 1 ≤ -365 := le_of_not_gt (fun h => e ⟨a,b,c,.inr h⟩)
    rcases d with d|d
    · exact .inl ⟨l.antisymm d,by linarith,c.le⟩
    exact .inr ⟨r.antisymm d,b.le,by linarith⟩
  rintro (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
  · exact ⟨⟨c,by linarith,by linarith,.inr (by linarith)⟩,fun h => by linarith only [a,h.2.1]⟩
  · exact ⟨⟨a.le,b,c,.inl (by linarith)⟩,fun h => by linarith only [a,h.1]⟩
  · exact ⟨⟨c,by linarith,a.le,.inl (by linarith)⟩,fun h => by linarith only [a,h.2.2.1]⟩
  · refine ⟨⟨by linarith,by linarith,c,.inl a.ge⟩,?_⟩
    rintro ⟨_,_,_,h|h⟩ <;> linarith
  refine ⟨⟨by linarith,b,by linarith,.inr a.ge⟩,?_⟩
  rintro ⟨_,_,_,h|h⟩ <;> linarith

theorem boundary : frontier P = fence.boundary ℝ := by
  ext p
  rw [border,Polygon.boundary,mem_iUnion]
  simp_rw [Polygon.edgeSet_eq_image_edgePath,mem_image,edge]
  constructor
  · rintro (⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩)
    · refine ⟨0,(p 0+20000365)/40000365,⟨by linarith,by linarith⟩,?_⟩
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> linarith
    · refine ⟨1,(p 1+20000000)/40000000,⟨by linarith,by linarith⟩,?_⟩
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> linarith
    · refine ⟨2,(20000000-p 0)/40000365,⟨by linarith,by linarith⟩,?_⟩
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> linarith
    · refine ⟨3,(20000000-p 1)/20000000,⟨by linarith,by linarith⟩,?_⟩
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> linarith
    · refine ⟨4,-p 1/20000000,⟨by linarith,by linarith⟩,?_⟩
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> linarith
  rintro ⟨i,t,⟨ht,ht'⟩,rfl⟩
  fin_cases i <;> norm_num [side,pt] <;> grind

theorem region : SimpleRegion P :=
  ⟨compact,⟨0,inside (by norm_num [Core])⟩,regular,5,by decide,fence,boundary,simple⟩

#print axioms region
end Piercing.Notch



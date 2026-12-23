import Hard
open Set
noncomputable section
namespace Piercing.Notch

def P : Set Plane := {p | p 0 ≤ 20000000 ∧ -20000000 ≤ p 1 ∧ p 1 ≤ 20000000 ∧
  (-365 ≤ p 0 + p 1 ∨ -365 ≤ p 0 - p 1)}

def Core : Set Plane := {p | p 0 < 20000000 ∧ -20000000 < p 1 ∧ p 1 < 20000000 ∧
  (-365 < p 0 + p 1 ∨ -365 < p 0 - p 1)}

theorem closed : IsClosed P := by
  unfold P
  simp only [ofPred_and,ofPred_or]
  repeat' first | apply IsClosed.inter | apply IsClosed.union | apply isClosed_le | fun_prop

theorem compact : IsCompact P := by
  apply (isCompact_closedBall (0:Plane) 40000000).of_isClosed_subset closed
  intro p hp
  change p 0 ≤ _ ∧ _ ≤ p 1 ∧ p 1 ≤ _ ∧ _ at hp
  rw [Metric.mem_closedBall]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [dist_sq,PiLp.zero_apply,PiLp.zero_apply,sub_zero,sub_zero]
  have a : |p 0| ≤ 20000365 := abs_le.mpr (by rcases hp with ⟨a,b,c,d|d⟩ <;> constructor <;> linarith)
  have b : |p 1| ≤ 20000000 := abs_le.mpr ⟨hp.2.1,hp.2.2.1⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) a 2
  have h' := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at h h'
  linarith

theorem inside : Core ⊆ interior P := by
  apply interior_maximal
  · rintro p ⟨x,y,z,a|a⟩
    · exact ⟨x.le,y.le,z.le,.inl a.le⟩
    exact ⟨x.le,y.le,z.le,.inr a.le⟩
  unfold Core
  simp only [ofPred_and,ofPred_or]
  repeat' first | apply IsOpen.inter | apply IsOpen.union | apply isOpen_lt | fun_prop

theorem inner : interior P = Core := by
  apply Subset.antisymm _ inside
  intro p hp
  obtain ⟨t,ht,h⟩ := shift_inside isOpen_interior hp p
  have H := interior_subset h
  simp only [P,Core,mem_ofPred_eq,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at H ⊢
  have cut {a b : ℝ} (le : a+t*a ≤ b) (hb : 0 < b) : a < b := by
    by_contra! hn
    linarith only [le,hn,mul_pos ht (hb.trans_le hn)]
  obtain ⟨a,b,c,d⟩ := H
  refine ⟨cut a (by norm_num),?_,cut c (by norm_num),?_⟩
  · linarith only [cut (a := -p 1) (b := 20000000) (by linarith) (by norm_num)]
  rcases d with h|h
  · left;linarith only [cut (a := -(p 0+p 1)) (b := 365) (by linarith) (by norm_num)]
  right;linarith only [cut (a := -(p 0-p 1)) (b := 365) (by linarith) (by norm_num)]

theorem regular : closure (interior P) = P := by
  apply Subset.antisymm (closure_minimal interior_subset closed)
  intro p hp
  apply mem_closure_iff.mpr
  intro U hu hu'
  have op : IsOpen {t : ℝ | (1-t) • p ∈ U ∧ t < 1} := by
    rw [ofPred_and]
    exact (hu.preimage (show Continuous (fun t : ℝ => (1-t) • p) by fun_prop)).inter isOpen_Iio
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp op 0 (by simp [hu'])
  let t := ε/2
  have ht : 0 < t := by unfold t;linarith
  have h := he (show t ∈ Metric.ball (0:ℝ) ε by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht];unfold t;linarith)
  have g : (1-t) • p ∈ U ∧ t < 1 := by simpa using h
  refine ⟨_,g.1,inside ?_⟩
  have cut {a b : ℝ} (le : a ≤ b) (hb : 0 < b) : (1-t)*a < b :=
    (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr g.2.le)).trans_lt (by nlinarith)
  simp only [P,Core,mem_ofPred_eq,PiLp.smul_apply,smul_eq_mul] at hp ⊢
  obtain ⟨a,b,c,d⟩ := hp
  refine ⟨cut a (by norm_num),?_,cut c (by norm_num),?_⟩
  · linarith only [cut (a := -p 1) (b := 20000000) (by linarith) (by norm_num)]
  rcases d with h|h
  · left;linarith only [cut (a := -(p 0+p 1)) (b := 365) (by linarith) (by norm_num)]
  right;linarith only [cut (a := -(p 0-p 1)) (b := 365) (by linarith) (by norm_num)]

end Piercing.Notch


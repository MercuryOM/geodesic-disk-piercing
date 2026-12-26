import ArcDerivative
open Set
noncomputable section
namespace Piercing.Simplified.Arc
variable {a b t x y A B u v r w d : ℝ}

variable {H J K : ℝ → ℝ}
theorem support_self (H J : ℝ → ℝ) (t : ℝ) :
    support H J (X t) (Y t) t = H t := by
  unfold support
  rw [show X t*X t+Y t*Y t=1 by linarith only [quarter_unit t]]
  ring

theorem support_le (h : Bend H J K) (ha : 0 ≤ a) (ht : a ≤ t) (hb : t ≤ b)
    (curv : ∀ r ∈ Icc a b, 0 ≤ K r) :
    support H J (X a) (Y a) t ≤ H a ∧ support H J (X b) (Y b) t ≤ H b := by
  have s (x y : ℝ) : Differentiable ℝ (support H J x y) :=
    fun r => (support_deriv h x y r).differentiableAt
  have l : AntitoneOn (support H J (X a) (Y a)) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (s _ _).continuous.continuousOn
      (s _ _).differentiableOn
    intro r hr
    have q : r ∈ Icc a b := interior_subset hr
    rw [(support_deriv h _ _ r).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by unfold speed;positivity) (curv _ q))
      (by linarith only [positive_det ha q.1])
  have r : MonotoneOn (support H J (X b) (Y b)) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (s _ _).continuous.continuousOn
      (s _ _).differentiableOn
    intro r hr
    have q : r ∈ Icc a b := interior_subset hr
    rw [(support_deriv h _ _ r).deriv]
    exact mul_nonneg (mul_nonneg (by unfold speed;positivity) (curv _ q))
      (positive_det (ha.trans q.1) q.2)
  have ab := ht.trans hb
  exact ⟨(l (left_mem_Icc.mpr ab) ⟨ht,hb⟩ ht).trans_eq (support_self _ _ _),
    (r ⟨ht,hb⟩ (right_mem_Icc.mpr ab) hb).trans_eq (support_self _ _ _)⟩

theorem homogeneous (h : Bend H J K) (ha : 0 ≤ a) (ab : a < b)
    (curv : ∀ r ∈ Icc a b, 0 ≤ K r)
    (left : H a ≤ 2*(x*X a+y*Y a)) (right : H b ≤ 2*(x*X b+y*Y b))
    (ht : a ≤ t) (hb : t ≤ b) : H t ≤ 2*(x*X t+y*Y t) := by
  obtain ⟨l,r⟩ := support_le h ha ht hb curv
  obtain ⟨u,v,up,vp,_,ex,ey⟩ := quarter_cone ha ht hb ab
  have eq : H t = u*support H J (X a) (Y a) t+v*support H J (X b) (Y b) t := by
    calc
      _ = support H J (X t) (Y t) t := (support_self _ _ _).symm
      _ = _ := by unfold support;rw [ex,ey];ring
  rw [eq,ex,ey]
  linarith only [mul_le_mul_of_nonneg_left (l.trans left) up,mul_le_mul_of_nonneg_left (r.trans right) vp]

#print axioms homogeneous
end Piercing.Simplified.Arc

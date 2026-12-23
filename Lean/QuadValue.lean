import QuadRoute
namespace Piercing.Long
variable {ρ t s P Z D K N M x y u : ℝ}

def Dual (K N P Z M : ℝ) : Prop :=
  0 ≤ K ∧ N^2 ≤ K^2 ∧ P^2 ≤ Z^2 ∧
    (M ≤ N*P ∨ (M-N*P)^2 ≤ (K^2-N^2)*(Z^2-P^2))

def Test (ρ s P Z D : ℝ) : Prop :=
  0 < D ∧ Dual (2*(D+Z-ρ)) (2*P-s) P Z (Z^2+(Z-ρ)*(2*D+Z-ρ))

theorem Dual.lower (h : Dual K N P Z M)
    (hu : 0 ≤ u) (he : u^2 = (t-P)^2+(Z^2-P^2)) : M ≤ K*u+N*t := by
  have lo : 0 ≤ K*u+N*(t-P) := by
    have bound : -(N*(t-P)) ≤ K*u := by
      apply le_of_sq_le_sq _ (mul_nonneg h.1 hu)
      rw [neg_sq,mul_pow,mul_pow,he]
      exact mul_le_mul h.2.1 (le_add_of_nonneg_right (sub_nonneg.mpr h.2.2.1))
        (sq_nonneg _) (sq_nonneg _)
    linarith only [bound]
  rcases h.2.2.2 with a|a
  · linarith only [lo,a]
  have sq : M-N*P ≤ K*u+N*(t-P) := by
    apply le_of_sq_le_sq _ lo
    apply a.trans
    linarith only [sq_nonneg (K*(t-P)+N*u),
      congrArg (fun w => (K^2-N^2)*w) he]
  linarith only [sq]

theorem Test.value (h : Test ρ s P Z D) (ht : 0 ≤ t) (hs : t ≤ s)
    (hu : 0 ≤ u) (he : u^2 = Z^2+t^2-2*t*P) :
    0 ≤ ρ+u-Z ∧ t*(s-t) ≤ (ρ+u-Z)*(2*D-(ρ+u-Z)) := by
  have low := h.2.lower (t := t) hu (by linarith only [he])
  have ok : t*(s-t) ≤ (ρ+u-Z)*(2*D-(ρ+u-Z)) := by linarith only [he,low]
  refine ⟨?_,ok⟩
  by_contra! hn
  exact (mul_neg_of_neg_of_pos hn (by linarith only [h.1,hn])).not_ge
    ((mul_nonneg ht (sub_nonneg.mpr hs)).trans ok)

#print axioms Test.value
end Piercing.Long

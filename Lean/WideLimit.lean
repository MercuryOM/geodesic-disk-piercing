import Wide
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {k : ℝ}

theorem KTest.wide (hk : 0 < k) (hk1 : k < 1/3)
    (angle : 1 ≤ 16*k^2*(1-k^2)) : KTest k (1/k) := by
  let t := Real.sqrt (3/4)
  let y := Real.sqrt (1-k^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ss : t^2=3/4 := Real.sq_sqrt (by norm_num)
  have yy : y^2=1-k^2 := Real.sq_sqrt (by nlinarith only [hk,hk1])
  have h1 : (1/2:ℝ)*(1-2*k^2) ≤ t*(2*k*y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow t,mul_pow (2*k),ss,yy]
    linarith only [angle]
  refine ⟨1/2,t,le_rfl,by norm_num,ht,by linarith only [ss],?_,?_⟩
  · change (1/2:ℝ)*(1-2*k^2)-t*(2*k*y) ≤ _
    linarith only [h1]
  rw [one_div,inv_mul_le_iff₀ hk,mul_one]
  change |(1/2:ℝ)*y-t*k| ≤ k
  apply le_of_sq_le_sq _ hk.le
  rw [sq_abs,sub_sq,mul_pow t,ss,mul_pow,yy]
  linarith only [h1]

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B r : ℝ} {F : Plane → Plane} {u v w : Plane}

def Obstruction (k ρ B : ℝ) := ∀ r, KTest k r → r*ρ ≤ B ∨ ρ ≤ B*k

theorem Supported.obstruction (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (hk1 : gapK u v < 1/3) :
    Obstruction (gapK u v) ρ B := by
  intro r hr
  by_contra! hn
  exact fail (s.test hk1 hr hn.1 hn.2)

theorem Obstruction.wide (h : Obstruction k ρ B) (hk : 0 < k) (hk1 : k < 1/3)
    (angle : 1 ≤ 16*k^2*(1-k^2)) : ρ/k ≤ B := by
  rcases h _ (KTest.wide hk hk1 angle) with h|h
  · rwa [one_div,inv_mul_eq_div] at h
  exact (div_le_iff₀ hk).mpr h

theorem Obstruction.radius (h : Obstruction k ρ B) (hb : 0 ≤ B) (test : KTest k r)
    (hr : 0 ≤ r) (hrk : r*k ≤ 1) : r*ρ ≤ B := by
  rcases h _ test with h|h
  · exact h
  linarith only [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left hrk hb]

theorem Obstruction.caps (h : Obstruction k ρ B) (hb : 0 ≤ B)
    (lo : 1/4 ≤ k) (hi : k < 1/3) :
    3*ρ ≤ B ∧ (k ≤ 0.294 → 3.4*ρ ≤ B) := by
  constructor
  · exact h.radius hb (test24 (by linarith) hi) (by norm_num) (by linarith)
  intro he
  exact h.radius hb (test25 (by linarith) hi) (by norm_num) (by linarith)

#print axioms Obstruction.wide
#print axioms Obstruction.caps
end Piercing

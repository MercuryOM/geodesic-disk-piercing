import CapWide
noncomputable section
namespace Piercing.Cap

/-- Pointwise constraints only, in units of the minimizer radius.
Both targets have X < 0, so the extra test restricted to X ≥ 0.65 is inactive. -/
def Allows (k U V X Y d r A Z H L : ℝ) : Prop :=
  let D := X*U+Y*V
  0 < d ∧ d ≤ 3 ∧ 1 ≤ r ∧ d-1 ≤ r ∧ X < 0 ∧ X^2+Y^2 = 1 ∧
  0 ≤ V ∧ U^2+V^2 = 1 ∧ 0 ≤ H ∧ H < 1 ∧
  H = 1-(1+Z)/A ∧ min d (1+L*d) ≤ r ∧
  1+d*(Real.sqrt (1-k^2)*|Y|+k*X) ≤ r ∧
  1+d*max 0 (Real.sqrt (1-D^2)*Real.sqrt (1-H^2)-|D| * H) ≤ r ∧
  max 0 (Real.sqrt (d^2-2*A*D*d+A^2)-A+Z) ≤ r ∧ d-r ≤ A*(1+D)-Z

def Misses4 (X Y d r : ℝ) (sites : List (ℤ × ℤ)) : Prop :=
  ∀ p ∈ sites, r^2 < (d*X-(p.1:ℝ)/1000000)^2+(d*Y-(p.2:ℝ)/1000000)^2

theorem root_bound {x y : ℝ} (h : 0 ≤ y ∧ x ≤ y^2) : Real.sqrt x ≤ y :=
  (Real.sqrt_le_iff).mpr h

def narrow8 : List (ℤ × ℤ) :=
  [(-18234,-355681),(1619461,340024),(-148852,2422282),(1155064,-2078031)]
def wide47 : List (ℤ × ℤ) :=
  [(-427590,378814),(1420763,104476),(51608,2376432),(435711,-2119630)]

set_option maxHeartbeats 2000000 in
theorem narrow_miss :
    let k : ℝ := 4071/15929
    let U : ℝ := 24/25
    0.25 ≤ k ∧ k < cutoff ∧ k ≤ 0.258820 ∧ 0.956250 ≤ U ∧ U ≤ 0.978125 ∧
    0.65 ≤ U ∧ U ≤ 1 ∧
    Allows k U (7/25) (-55/73) (48/73) 1.53 1.7 4 0.65 0.5875 0.30 ∧
    Misses4 (-55/73) (48/73) 1.53 1.7 narrow8 := by
  dsimp only
  refine ⟨by norm_num,by linarith only [cutoff_bounds.1],by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,?_,?_⟩
  · unfold Allows
    dsimp only
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,min_le_of_right_le (by norm_num),
      ?_,?_,max_le (by norm_num) ?_,by norm_num⟩
    · norm_num
    · let D : ℝ := -55/73*(24/25)+48/73*(7/25)
      have h := mul_le_mul (root_bound (x := 1-D^2) (y := 0.843) (by norm_num [D]))
        (root_bound (x := 1-0.5875^2) (y := 0.81) (by norm_num)) (Real.sqrt_nonneg _) (by norm_num)
      unfold D at h
      rw [max_def]
      split <;> norm_num at *; linarith only [h]
    linarith only [root_bound (x := 1.53^2-2*4*(-55/73*(24/25)+48/73*(7/25))*1.53+4^2)
      (y := 5.05) (by norm_num)]
  intro p hp
  simp only [narrow8,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num

set_option maxHeartbeats 2000000 in
theorem wide_miss :
    let k : ℝ := 301/949
    let U : ℝ := 63/65
    let A := 1/(2*k*U)
    cutoff ≤ k ∧ k < 1/3 ∧ 0.313667 ≤ k ∧ k ≤ 0.321162 ∧
    0.968661 ≤ U ∧ U ≤ 0.979107 ∧ 2*k/(1-k) < U ∧
    Allows k U (16/65) (-21/29) (-20/29) 1.95 1.91 A 0 (1-1/A) 0.205 ∧
    Misses4 (-21/29) (-20/29) 1.95 1.91 wide47 := by
  dsimp only
  refine ⟨by linarith only [cutoff_bounds.2],by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,by norm_num,?_,?_⟩
  · unfold Allows
    dsimp only
    refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,min_le_of_right_le (by norm_num),
      ?_,?_,max_le (by norm_num) ?_,by norm_num⟩
    · norm_num
    · let D : ℝ := -21/29*(63/65)+ -20/29*(16/65)
      have h := mul_le_mul (root_bound (x := 1-D^2) (y := 0.491) (by norm_num [D]))
        (root_bound (x := 1-(1-1/(1/(2*(301/949)*(63/65))))^2) (y := 1) (by norm_num))
        (Real.sqrt_nonneg _) (by norm_num)
      unfold D at h
      rw [max_def]
      split <;> norm_num at *; linarith only [h]
    let A : ℝ := 1/(2*(301/949)*(63/65))
    have h := root_bound (x := 1.95^2-2*A*(-21/29*(63/65)+ -20/29*(16/65))*1.95+A^2)
      (y := 3.5) (by norm_num [A])
    unfold A at h
    linarith only [h]
  intro p hp
  simp only [wide47,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> norm_num

#print axioms narrow_miss
#print axioms wide_miss
end Piercing.Cap




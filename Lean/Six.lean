import Pentagon
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Notch

abbrev I := Fin 6
def coord : I → ℤ × ℤ :=
  ![(-5180000,17760000),(-5180000,-17760000),(18500000,0),
    (5700000,17600000),(5700000,-17600000),(150,0)]
def rad : I → ℤ := ![18499900,18499900,18499900,18499901,18499901,148]
def len : I → ℤ := ![18500000,18500000,18500000,18500000,18500000,150]
def xy (a : ℤ × ℤ) : Plane := pt a.1 a.2
def C (i : I) := xy (coord i)
def R (i : I) : ℝ := rad i
def L (i : I) : ℝ := len i

def Both (p : Plane) := p 0 ≤ 20000000 ∧ -20000000 ≤ p 1 ∧ p 1 ≤ 20000000 ∧
  -365 ≤ p 0 + p 1 ∧ -365 ≤ p 0 - p 1

theorem Both.mem {p : Plane} (h : Both p) : p ∈ P :=
  ⟨h.1,h.2.1,h.2.2.1,.inl h.2.2.2.1⟩

theorem Both.see {p q : Plane} (h : Both p) (hq : q ∈ P) : Visible P p q := by
  intro t ht
  have h0 := ht.1
  have h1 := sub_nonneg.mpr ht.2
  have a {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b) : x+t*(y-x) ≤ b := by
    linarith only [mul_le_mul_of_nonneg_left hx h1,mul_le_mul_of_nonneg_left hy h0]
  obtain ⟨a1,a2,a3,a4,a5⟩ := h
  obtain ⟨b1,b2,b3,b4⟩ := hq
  simp only [P,mem_ofPred_eq,linePt,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  refine ⟨a a1 b1,?_,a a3 b3,?_⟩
  · linarith only [a (neg_le_neg a2) (neg_le_neg b2)]
  rcases b4 with b|b
  · left;linarith only [a (neg_le_neg a4) (neg_le_neg b)]
  right;linarith only [a (neg_le_neg a5) (neg_le_neg b)]

theorem origin : Both 0 := by norm_num [Both]

theorem centers (i : I) : C i ∈ P := by
  fin_cases i <;> norm_num [C,coord,xy,pt,P]

theorem data (i : I) :
    0 < L i ∧ 100 ≤ R i ∧ L i - R i ≤ 100 ∧ 0 < L i - R i ∧
    0.32*L i ≤ R i-100 ∧ dist 0 (C i)^2 = (L i)^2 := by
  rw [dist_sq]
  fin_cases i <;> norm_num [L,R,len,rad,C,xy,coord,pt]

theorem length (i : I) : d P 0 (C i) = L i := by
  rw [(origin.see (centers i)).eq_dist]
  exact (sq_eq_sq₀ dist_nonneg (data i).1.le).mp (data i).2.2.2.2.2

theorem clearance : Clearance P 0 100 365 := by
  have h : closedBall (0:Plane) 365 ⊆ P := by
    intro p hp
    have e := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hp) 2
    rw [dist_sq,PiLp.zero_apply,PiLp.zero_apply,sub_zero,sub_zero] at e
    have a : |p 0| ≤ 365 := le_of_sq_le_sq (by rw [sq_abs];linarith [sq_nonneg (p 1)]) (by norm_num)
    have b : |p 1| ≤ 365 := le_of_sq_le_sq (by rw [sq_abs];linarith [sq_nonneg (p 0)]) (by norm_num)
    rw [abs_le] at a b
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    rcases le_total 0 (p 1) with h|h
    · left;linarith
    right;linarith
  refine ⟨by norm_num,h,⟨pt (-365) 0,?_,?_⟩,?_⟩
  · rw [border];norm_num [pt]
  · apply (sq_eq_sq₀ dist_nonneg (by norm_num)).mp
    rw [dist_sq];norm_num [pt]
  intro p hp
  by_contra! hn
  exact hp.2 (interior_maximal (ball_subset_closedBall.trans h) isOpen_ball
    (by rwa [mem_ball,dist_comm]))

#print axioms clearance
end Piercing.Notch

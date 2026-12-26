import Scalar
noncomputable section
namespace Piercing.Simplified
def len (x y : ℝ) := Real.sqrt (x^2+y^2)
theorem len_nn (x y : ℝ) : 0 ≤ len x y := Real.sqrt_nonneg _
theorem len_sq (x y : ℝ) : len x y ^ 2 = x^2+y^2 := Real.sq_sqrt (by positivity)
theorem len_le {x y h : ℝ} (a : 0 ≤ h ∧ x^2+y^2 ≤ h^2) : len x y ≤ h :=
  le_of_sq_le_sq (by rw [len_sq];exact a.2) a.1

variable {u v a b x y p q t l r c d e : ℝ}
theorem len_mix (hu : 0 ≤ u) (hv : 0 ≤ v) (x y a b : ℝ) :
    len (u*x+v*a) (u*y+v*b) ≤ u*len x y+v*len a b := by
  have h : x*a+y*b ≤ len x y*len a b := by
    apply le_of_sq_le_sq _ (mul_nonneg (len_nn _ _) (len_nn _ _))
    rw [mul_pow,len_sq,len_sq]
    linarith only [sq_nonneg (x*b-y*a)]
  apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg hu (len_nn _ _)) (mul_nonneg hv (len_nn _ _)))
  rw [len_sq,add_sq (u*len x y),mul_pow,mul_pow,len_sq,len_sq]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hu hv)]

theorem weights (lo : l ≤ t) (hi : t ≤ r) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ u*l+v*r=t := by
  rcases (lo.trans hi).eq_or_lt with h|h
  · exact ⟨1,0,zero_le_one,le_rfl,by ring,by linarith⟩
  have h' := sub_pos.mpr h
  refine ⟨(r-t)/(r-l),(t-l)/(r-l),div_nonneg (sub_nonneg.mpr hi) h'.le,
    div_nonneg (sub_nonneg.mpr lo) h'.le,?_,?_⟩ <;> field_simp <;> ring

structure Line2 where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
namespace Line2
variable (s : Line2)
def xAt (z : ℝ) := s.x+z*s.a
def yAt (z : ℝ) := s.y+z*s.b
def distAt (p q z : ℝ) := len (s.xAt z-p) (s.yAt z-q)
def Check (p q c d e z : ℝ) :=
  0 ≤ c+d*s.xAt z+e*s.yAt z ∧
  (s.xAt z-p)^2+(s.yAt z-q)^2 ≤ (c+d*s.xAt z+e*s.yAt z)^2
def Slope (d e : ℝ) := 0 ≤ d*s.a+e*s.b ∧ s.a^2+s.b^2 ≤ (d*s.a+e*s.b)^2

theorem combo (p q : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (sum : u+v=1) (at' : u*l+v*r=t) :
    s.distAt p q t ≤ u*s.distAt p q l+v*s.distAt p q r := by
  have eq (a b : ℝ) : a+t*b = u*(a+l*b)+v*(a+r*b) := by
    linarith only [congrArg (fun z => z*a) sum,congrArg (fun z => z*b) at']
  unfold distAt xAt yAt
  simp only [show ∀ a b c : ℝ, a+b-c = a-c+b by intros;ring]
  rw [eq (s.x-p) s.a,eq (s.y-q) s.b]
  exact len_mix hu hv _ _ _ _

theorem segment (lo : l ≤ t) (hi : t ≤ r) (h1 : s.Check p q c d e l) (h2 : s.Check p q c d e r) :
    s.distAt p q t ≤ c+d*s.xAt t+e*s.yAt t := by
  obtain ⟨u,v,hu,hv,sum,at'⟩ := weights lo hi
  refine (s.combo p q hu hv sum at').trans ?_
  have L : s.distAt p q l ≤ c+d*s.xAt l+e*s.yAt l := len_le h1
  have R : s.distAt p q r ≤ c+d*s.xAt r+e*s.yAt r := len_le h2
  refine (add_le_add (mul_le_mul_of_nonneg_left L hu) (mul_le_mul_of_nonneg_left R hv)).trans_eq ?_
  unfold xAt yAt
  linarith only [congrArg (fun z => z*(c+d*s.x+e*s.y)) sum,
    congrArg (fun z => z*(d*s.a+e*s.b)) at']

theorem tail (lo : l ≤ t) (h1 : s.Check p q c d e l) (h2 : s.Slope d e) :
    s.distAt p q t ≤ c+d*s.xAt t+e*s.yAt t := by
  have h := len_mix zero_le_one (sub_nonneg.mpr lo) (s.xAt l-p) (s.yAt l-q) s.a s.b
  rw [one_mul,one_mul,one_mul,
    show s.xAt l-p+(t-l)*s.a=s.xAt t-p by unfold xAt;ring,
    show s.yAt l-q+(t-l)*s.b=s.yAt t-q by unfold yAt;ring] at h
  have h' : len s.a s.b ≤ d*s.a+e*s.b := len_le h2
  have g : len (s.xAt l-p) (s.yAt l-q) ≤ c+d*s.xAt l+e*s.yAt l := len_le h1
  unfold distAt
  unfold xAt yAt at h g ⊢
  linarith only [h,g,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr lo)]

theorem band (lo : l ≤ t) (hi : t ≤ r) (hl : 0 ≤ c+d*s.xAt l+e*s.yAt l)
    (hr : 0 ≤ c+d*s.xAt r+e*s.yAt r) : 0 ≤ c+d*s.xAt t+e*s.yAt t := by
  obtain ⟨u,v,hu,hv,sum,at'⟩ := weights lo hi
  unfold xAt yAt at hl hr ⊢
  linarith only [mul_nonneg hu hl,mul_nonneg hv hr,congrArg (fun z => z*(c+d*s.x+e*s.y)) sum,
    congrArg (fun z => z*(d*s.a+e*s.b)) at']

#print axioms segment
#print axioms tail
end Line2
end Piercing.Simplified

import ArcHomogeneous
open Set
noncomputable section
namespace Piercing.Simplified.Arc
variable {a b t x y A B u v r w d : ℝ}

variable {p q s l m T c : ℝ}

def Safe (A x y B u v d : ℝ) : Prop :=
  (A=1 ∧ x=0 ∧ y=0 ∧ 1 ≤ d ∧ 0 ≤ B) ∨
  (1.001 ≤ A ∧ x ≤ 0 ∧ 0 ≤ y ∧ x^2+y^2 ≤ A^2 ∧ 0 ≤ d ∧
   ((u=0 ∧ v=0 ∧ 0 ≤ B ∧ B*(6*A*1.001-3) ≤ 2*A) ∨
    (B=0 ∧ ((x = -A ∧ y=0 ∧ 0 ≤ u ∧ u^2+v^2 ≤ (16/(25*A))^2) ∨
      (u^2+v^2 ≤ (1/6)^2) ∨ (u=1/3 ∧ v=0 ∧ A ≤ 3)))))

theorem limit_dot (n : p^2+q^2=1) (cp : 0 ≤ c) (e : u^2+v^2 ≤ c^2) :
    u*p+v*q ≤ c := by
  apply le_of_sq_le_sq _ cp
  linarith only [e,congrArg (fun z => (u^2+v^2)*z) n,sq_nonneg (u*q-v*p)]

theorem constant_safe (ap : 1.001 ≤ A) (bp : 0 ≤ B) (bd : B*(6*A*1.001-3) ≤ 2*A)
    (dp : 0 ≤ d) (su : s ≤ 1.001) (te : T^2 ≤ 2*A*s-s^2) :
    0 ≤ 2*A+B*(d-s^2)-2*B*(T^2+s*(A-s))-4*0*s*T := by
  have le : 6*A*s-3*s^2 ≤ 6*A*1.001-3 := by
    linarith only [sq_nonneg (1-s),mul_nonneg (show 0 ≤ A-1 by linarith) (sub_nonneg.mpr su)]
  linarith only [bd,mul_le_mul_of_nonneg_left le bp,mul_le_mul_of_nonneg_left te bp,mul_nonneg bp dp]

theorem linear_safe (ap : 1.001 ≤ A) (sp : 0 ≤ s) (su : s ≤ 1.001)
    (tp : 0 ≤ T) (te : T^2 ≤ 2*A*s-s^2)
    (case : (l ≤ 16/(25*A) ∧ m*A ≤ 16/(25*A)*(A-s)) ∨
       (l ≤ 1/6 ∧ m ≤ 1/6) ∨ (l ≤ 1/3 ∧ m ≤ 0 ∧ A ≤ 3)) :
    0 ≤ 2*A-2*l*(T^2+s*(A-s))-4*m*s*T := by
  have pos : 0 < A := by linarith
  have sn := sub_nonneg.mpr (su.trans ap)
  have tl : T ≤ A := by nlinarith only [pos,te,sq_nonneg (s-A)]
  have nn := add_nonneg (sq_nonneg T) (mul_nonneg sp sn)
  rcases case with ⟨lh,mh⟩|⟨lh,mh⟩|⟨lh,mh,ah⟩
  · let c := 16/(25*A)
    have cp : 0 < c := by unfold c;positivity
    have e : c*(25*A)=16 := div_mul_cancel₀ _ (by positivity)
    have cost : m*T ≤ c*(A-s) := by
      rcases le_total m 0 with h|h
      · exact (mul_nonpos_of_nonpos_of_nonneg h tp).trans (mul_nonneg cp.le sn)
      exact (mul_le_mul_of_nonneg_left tl h).trans mh
    have le : 5*A*s-4*s^2 ≤ 25*A^2/16 := by linarith only [sq_nonneg (5*A-8*s)]
    change l ≤ c at lh
    linarith only [mul_le_mul_of_nonneg_right lh nn,mul_le_mul_of_nonneg_left te cp.le,
      mul_le_mul_of_nonneg_right cost sp,mul_le_mul_of_nonneg_left le cp.le,
      congrArg (fun t => A*t) e]
  · linarith only [mul_le_mul_of_nonneg_right lh nn,te,
      mul_le_mul_of_nonneg_right mh (mul_nonneg sp tp),mul_le_mul_of_nonneg_left tl sp,
      mul_le_mul_of_nonneg_left su pos.le,sq_nonneg s,pos]
  have bound : 3*A*s-2*s^2 ≤ 3*A := by
    rcases le_total s 1 with l|l
    · linarith only [mul_le_mul_of_nonneg_left l pos.le,sq_nonneg s]
    nlinarith only [ah,su,l,mul_le_mul_of_nonneg_right ah (sub_nonneg.mpr l)]
  linarith only [mul_le_mul_of_nonneg_right lh nn,te,bound,
    mul_nonpos_of_nonpos_of_nonneg mh (mul_nonneg sp tp)]

theorem safe_curvature (safe : Safe A x y B u v d) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (lo : 0 ≤ line A x y t) (hi : line A x y t ≤ 1.001) :
    0 ≤ curvature A B d (line A x y) (slope x y) (line B u v) (slope u v) t := by
  have xp : 0 ≤ X t := div_nonneg (by nlinarith) (by positivity)
  have yp : 0 ≤ Y t := by unfold Y;positivity
  have n := quarter_unit t
  rcases safe with ⟨rfl,rfl,rfl,dd,bp⟩|⟨ap,xn,yp',xy,dp,case⟩
  · simp only [curvature,line,slope,neg_zero,zero_mul,add_zero,sub_self,mul_zero,sub_zero,one_pow]
    nlinarith only [mul_nonneg bp (sub_nonneg.mpr dd)]
  have tp : 0 ≤ slope x y t := add_nonneg (mul_nonneg (neg_nonneg.mpr xn) yp) (mul_nonneg yp' xp)
  have te : slope x y t^2 ≤ 2*A*line A x y t-line A x y t^2 := by
    unfold slope line
    linarith only [xy,congrArg (fun z => (x^2+y^2)*z) n]
  rcases case with ⟨rfl,rfl,bp,bd⟩|⟨rfl,alt⟩
  · simpa [curvature,line,slope] using constant_safe ap bp bd dp hi te
  unfold curvature
  rw [zero_mul,add_zero]
  apply linear_safe ap lo hi tp te
  rw [line,zero_add]
  rcases alt with ⟨rfl,rfl,up,uv⟩|uv|⟨rfl,rfl,ah⟩
  · have cp : 0 ≤ 16/(25*A) := by exact div_nonneg (by norm_num) (by linarith)
    have vh : v ≤ 16/(25*A) := by nlinarith only [cp,uv,sq_nonneg u]
    left
    refine ⟨limit_dot n cp uv,?_⟩
    unfold slope line
    linarith only [mul_le_mul_of_nonneg_right vh (mul_nonneg xp (show 0 ≤ A by linarith)),
      mul_nonneg (mul_nonneg up yp) (show 0 ≤ A by linarith)]
  · right;left
    exact ⟨limit_dot n (by norm_num) uv,limit_dot (p:=Y t) (q:=X t) (u:=-u) (v:=v)
      (by linarith only [n]) (by norm_num) (by rw [neg_sq];exact uv)⟩
  right;right
  unfold slope
  exact ⟨by nlinarith only [n,sq_nonneg (Y t)],by linarith,ah⟩

#print axioms safe_curvature
end Piercing.Simplified.Arc

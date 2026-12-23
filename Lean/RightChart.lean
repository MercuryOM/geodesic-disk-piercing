import RightLarge
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}

structure Frame (m v j : Plane) (σ C S : ℝ) : Prop where
  axis : ‖m‖ = 1
  support : ‖v‖ = 1
  ray : ‖j‖ = 1
  sign : |σ| = 1
  east : 0 < X m v
  south : Y m σ v < 0
  cos : X m j = C
  sin : Y m σ j = S
  cp : 0 < C
  sp : 0 ≤ S

def Pair (u w m v : Plane) (σ : ℝ) : Prop :=
  (u = -m ∧ w = v ∧ σ = 1) ∨ (u = v ∧ w = -m ∧ σ = -1)

theorem choose (last : Last P A radii o ρ B F u w x i y k a h j R C S) :
    ∃ m v σ, Pair u w m v σ ∧ Frame m v j σ C S := by
  have g := last.hard.supported
  have D := g.minimum.directions g.radial
  have hu := D.units _ g.first
  have hw := D.units _ g.second
  have hd := g.surrounds.1
  have val := (gap_values hu hw hd last.hard.small).2.1
  have uv : ⟪u,w⟫ < 0 := by
    nlinarith only [val,last.long,show 0 ≤ gapK u w by unfold gapK;positivity]
  have f := opposed_fan hd last.sector
  have build {m v : Plane} {σ : ℝ}
      (pair : Pair u w m v σ) (hm : ‖m‖ = 1) (hv : ‖v‖ = 1)
      (sg : |σ| = 1) (p : 0 < X m v) (l : Y m σ v < 0) (b : X m j = C)
      (n : 0 ≤ Y m σ j) : ∃ m v σ, Pair u w m v σ ∧ Frame m v j σ C S := by
    refine ⟨m,v,σ,pair,hm,hv,last.unit,sg,p,l,b,?_,last.cpos,last.spos⟩
    have eq := unit_xy hm sg last.unit
    rw [b] at eq
    nlinarith only [n,last.circle,eq,last.spos]
  rcases le_total (-⟪w,j⟫) (-⟪u,j⟫) with y|y
  · apply build (m := -u) (v := w) (σ := 1) (.inl ⟨by simp,rfl,rfl⟩)
      (by rwa [norm_neg]) hw abs_one
    · rw [X,inner_neg_right,real_inner_comm u w];linarith
    · rw [Y,dnegL,one_mul];linarith
    · rw [X,inner_neg_right,real_inner_comm u j,last.cosine,max_eq_left y]
    rw [Y,one_mul,dnegL,← det_flip];exact f.1
  apply build (m := -w) (v := u) (σ := -1) (.inr ⟨rfl,by simp,rfl⟩)
    (by rwa [norm_neg]) hu (by norm_num)
  · rw [X,inner_neg_right];linarith
  · rw [Y,dnegL,neg_one_mul,neg_neg,det_flip];linarith
  · rw [X,inner_neg_right,real_inner_comm w j,last.cosine,max_eq_right y]
  rw [Y,neg_one_mul,dnegL,neg_neg];exact f.2

theorem vector (hm : ‖m‖ = 1) (sg : |σ| = 1) (eq : c^2+U^2 = 1) :
    ∃ e, ‖e‖ = 1 ∧ X m e = c ∧ Y m σ e = U := by
  have sq : σ^2 = 1 := by rw [← sq_abs,sg,one_pow]
  refine ⟨Cap.vec m c (σ*U),Cap.unit hm (by rw [mul_pow,sq,one_mul];exact eq),?_,?_⟩
  · rw [X,Cap.vec,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hm,real_inner_comm m (Grid.turn m),Grid.dot_turn,det_same];ring
  rw [Y,Cap.vec,det_mix,det_same,← Grid.dot_turn,real_inner_self_eq_norm_sq,Grid.norm_turn,hm]
  linear_combination U*sq

theorem Frame.below (d : Frame m v j σ C S) (cp : 0 ≤ X m e) (fp : 0 ≤ Y m σ e) :
    ⟪v,e⟫ ≤ X m e := by
  have n := unit_xy d.axis d.sign d.support
  have a : X m v ≤ 1 := by nlinarith only [n,sq_nonneg (Y m σ v)]
  rw [dot d.axis d.sign]
  linarith only [mul_le_mul_of_nonneg_right a cp,mul_nonpos_of_nonpos_of_nonneg d.south.le fp]

theorem Frame.fans (d : Frame m v j σ C S) (cp : 0 ≤ X m e) (fp : 0 < Y m σ e)
    (ord : X m e*S < Y m σ e*C) :
    InFan (-m) v (-e) ∧ Between e v j ∧ σ*det2 e v < 0 := by
  have g : σ*det2 (-m) v > 0 := by
    rw [dnegL,mul_neg];exact neg_pos.mpr d.south
  have p : σ*det2 e v < 0 := by
    rw [det d.axis]
    exact sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos cp d.south.le).trans_lt (mul_pos fp d.east))
  have y : 0 < σ*det2 (-m) (-e) := by rw [dnegL,dnegR,neg_neg];exact fp
  have r : σ*det2 e j < 0 := by rw [det d.axis,d.cos,d.sin];exact sub_neg.mpr ord
  have w : σ*det2 j v < 0 := by
    rw [det d.axis,d.cos,d.sin]
    exact sub_neg.mpr ((mul_neg_of_pos_of_neg d.cp d.south).trans_le (mul_nonneg d.sp d.east.le))
  refine ⟨?_,?_,p⟩
  · rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp d.sign with b|b
    · rw [b,one_mul] at g p y
      exact (fan_iff g).mpr ⟨y.le,by rw [dnegL];linarith⟩
    rw [b,neg_one_mul] at g p y
    apply InFan.swap
    apply (fan_iff (show 0 < det2 v (-m) by rw [det_flip];exact g)).mpr
    rw [det_flip v,dnegL,det_flip (-e) (-m)]
    constructor <;> linarith
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp d.sign with b|b
  · rw [b,one_mul] at p r w
    right
    rw [det_flip v e,det_flip v j,det_flip j e]
    constructor <;> [linarith;constructor <;> linarith]
  rw [b,neg_one_mul] at p r w
  left;constructor <;> [linarith;constructor <;> linarith]

#print axioms choose
#print axioms Frame.fans
end Piercing.Right

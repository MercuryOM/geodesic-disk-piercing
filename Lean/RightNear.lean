import RightScale
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}
variable {g : Plane} {i' : ι}

theorem coords (d0 : Frame m v j σ C S) (p : Shot m v j e n σ R C S l c U)
    (hg : ‖g‖ = 1) (fan : InFan g v e) :
    ∃ V : ℝ, 0 ≤ V ∧ ⟪e,g⟫^2+V^2 = 1 ∧
      X m g = c*⟪e,g⟫-U*V ∧ Y m σ g = U*⟪e,g⟫+c*V := by
  have sq : σ^2 = 1 := by rw [← sq_abs,d0.sign,one_pow]
  have sign : 0 ≤ σ*det2 e g := by
    by_contra! bad
    have a := mul_pos_of_neg_of_neg bad p.det
    linarith only [a,Mid.turn_sign fan,congrArg (fun x => x*det2 e g*det2 e v) sq]
  refine ⟨_,sign,?_,?_,?_⟩
  · rw [mul_pow,sq,one_mul,real_inner_comm g e,add_comm,unit_lagrange hg p.unitE]
  · rw [det d0.axis,dot d0.axis d0.sign,p.x,p.y]
    linear_combination -X m g*p.unit
  rw [det d0.axis,dot d0.axis d0.sign,p.x,p.y]
  linear_combination -Y m σ g*p.unit

theorem near_rate (last : Last P A radii o ρ B F u w x i y k a h j R C S)
    (pair : Pair u w m v σ) (mem : Long.Member P A radii o F u w z g) :
    1+(d P o (A z)-radii z)/ρ ≤ d P o (A z)/ρ*(1-h) ∧
    1+(d P o (A z)-radii z)/ρ ≤ d P o (A z)/ρ*(1-|X m g|) := by
  have supp := last.hard.supported
  have mn := supp.minimum
  have hp := mn.positive
  have hd : 0 < d P o (A z) := by linarith only [mem.1,hp,mn.radii z]
  have main := last.localRef.min z g mem
  rw [Grid.hstar,le_div_iff₀ hd] at main
  obtain ⟨am,av⟩ := pair.active supp
  have D := mn.directions supp.radial
  have proj := fan_positive (D.units _ am) (D.units _ av)
    (D.nonopp _ am _ av) (pair.fan.mp mem.2.2.2) (by
      intro h;have n := mem.2.1;rw [neg_eq_zero.mp h,norm_zero] at n;norm_num at n)
  rw [inner_neg_right,inner_add_left,inner_neg_left,real_inner_comm g m,real_inner_comm g v] at proj
  have pm := supp.projected am mem.2.2.1
  rw [inner_neg_right] at pm
  have pv := supp.projected av mem.2.2.1
  constructor
  · field_simp;linarith only [main]
  unfold X
  rcases le_total 0 ⟪g,m⟫ with e|e
  · rw [abs_of_nonneg e];field_simp;linarith only [pm]
  rw [abs_of_nonpos e];field_simp
  linarith only [pv,mul_lt_mul_of_pos_left proj hd]

theorem true_dir (last : Last P A radii o ρ B F u w x i y k a h j R C S)
    (mem : Long.Member P A radii o F u w z g) (low : d P o (A z) ≤ B) : unitDir o (A z) = g := by
  have supp := last.hard.supported
  have mn := supp.minimum
  have hp := mn.positive
  have hd : 0 < d P o (A z) := by linarith only [mem.1,hp,mn.radii z]
  have vis := Long.see supp.clearance (show dist o o ≤ B by rw [dist_self];exact hd.le.trans low)
    ((euclidean_le mn.region mn.origin (mn.centers z)).trans low)
  have eq := vis.eq_dist
  apply smul_right_injective Plane hd.ne'
  dsimp only
  rw [← mem.2.2.1,supp.radial.direct (mn.centers z) vis,eq,dir_mul (Ne.symm (dist_pos.mp (eq ▸ hd)))]

#print axioms near_rate
end Piercing.Right


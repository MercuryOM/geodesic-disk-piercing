import RightTight
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}

structure Offer (R C S l c U : ℝ) : Prop where
  unit : c^2+U^2 = 1
  east : 0 ≤ c
  north : 0 < U
  ord : c*S < U*C
  len : 0 < l
  inside : l ≤ R
  cap : c*l ≤ 1
  small : l ≤ 2+c*l ∨ (c = 0 ∧ Strip.Upright R C S l)
  aim : l*c < 1 → Aim R C S (l*c) (l*U)
  guard : ∃ V W : ℝ, V^2+W^2 = 1 ∧ l*U*W-l*c*V = 1 ∧ R*((1-V)*C+W*S) ≤ 2

theorem standard {x y : ℝ} (p : Strip.Point R C S x y) (unit : C^2+S^2 = 1)
    (rp : 1 ≤ R) (cp : 0 ≤ C) (band : R*(1-C) < 1.8)
    (xh : x ≤ 1) (ang : x*S < y*C) :
    ∃ l c U, Offer R C S l c U ∧ l*c = x ∧ l*U = y := by
  let l := Real.sqrt (x^2+y^2)
  have e : l^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have lp : 0 < l := Real.sqrt_pos.mpr (by linarith only [p.one])
  have x0 := p.x0
  have y0 := p.y0
  have ex := mul_div_cancel₀ x lp.ne'
  have ey := mul_div_cancel₀ y lp.ne'
  refine ⟨l,x/l,y/l,⟨?_,div_nonneg x0 lp.le,div_pos y0 lp,?_,lp,?_,?_,.inl ?_,?_,?_⟩,ex,ey⟩
  · rw [div_pow,div_pow,← add_div,← e,div_self (by positivity)]
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right lp];exact ang
  · exact le_of_sq_le_sq (e.trans_le p.inside.le) (by linarith)
  · rwa [div_mul_cancel₀ _ lp.ne']
  · rw [div_mul_cancel₀ _ lp.ne']
    exact le_of_sq_le_sq (e.trans_le p.short) (by positivity)
  · rw [ex,ey];exact ordinary p unit rp cp band
  rw [ex,ey];exact p.guard

theorem tall (p : Strip.Upright R C S l) (unit : C^2+S^2 = 1)
    (rp : 1 ≤ R) (cp : 0 < C) (band : 1.8 ≤ R*(1-C)) : Offer R C S l 0 1 := by
  refine ⟨by norm_num,le_rfl,one_pos,by simpa using cp,by linarith only [p.range.1],
    p.range.2.2.1.le,by simp,.inr ⟨rfl,p⟩,?_,?_⟩
  · intro _
    rw [mul_zero,mul_one]
    exact vertical p unit rp cp.le band
  simpa using p.guard

structure Shot (m v j e n : Plane) (σ R C S l c U : ℝ) : Prop extends Offer R C S l c U where
  unitE : ‖e‖ = 1
  unitN : ‖n‖ = 1
  x : X m e = c
  y : Y m σ e = U
  fan : InFan (-m) v (-e)
  between : Between e v j
  det : σ*det2 e v < 0
  normal : l*⟪n,e⟫ = 1
  budget : R*⟪n+v,j⟫ ≤ 2

theorem shoot (d : Frame m v j σ C S) (p : Offer R C S l c U) (rp : 0 ≤ R) :
    ∃ e n, Shot m v j e n σ R C S l c U := by
  obtain ⟨e,he,ex,ey⟩ := vector d.axis d.sign p.unit
  obtain ⟨V,W,norm,eq,bound⟩ := p.guard
  obtain ⟨n,hn,nx,ny⟩ := vector (c := -V) (U := W) d.axis d.sign (by rwa [neg_sq])
  obtain ⟨fan,bt,det⟩ := d.fans (e := e) (ex.symm ▸ p.east) (ey.symm ▸ p.north)
    (by rw [ex,ey];exact p.ord)
  refine ⟨e,n,p,he,hn,ex,ey,fan,bt,det,?_,?_⟩
  · rw [dot d.axis d.sign,nx,ny,ex,ey];linarith only [eq]
  have b := d.below (e := j) (by rw [d.cos];exact d.cp.le) (by rw [d.sin];exact d.sp)
  rw [d.cos] at b
  rw [inner_add_left,dot d.axis d.sign n j,nx,ny,d.cos,d.sin]
  linarith only [bound,mul_le_mul_of_nonneg_left b rp]

#print axioms shoot
end Piercing.Right

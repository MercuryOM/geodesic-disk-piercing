import LocalBudget
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
open Piercing.Right
variable {P : Set Plane} {o m v j a b u e q : Plane} {F : Plane → Plane} {f : ℝ → Plane}
  {σ B ρ k r s t h R D l x y V W H S C : ℝ}

theorem left_hit (fr : Frame P o m v j σ B ρ k)
    (z : Spot R (X m j) (Y m σ j) ⟪v,j⟫ (X m v) (Y m σ v) D l x y)
    (xe : l*X m e = x) (ye : l*Y m σ e = y)
    (cl : Clearance P o ρ B) (p : 0 < ρ) (scale : R*ρ = B)
    (dp : 1 ≤ D) (dr : D*ρ ≤ r) (db : D*ρ ≤ B)
    (hs : d P o b-s = ρ) (miss : 0 < d P o a-r) (loss : d P o a-r ≤ ρ)
    (G : Sweep P o a b u v r s F f)
    (pass : Passage P o q e (t*(l*ρ))) (eq : d P a q+d P b q = d P a b)
    (de : 0 < σ*det2 v e) (dj : 0 < σ*det2 j e) :
    o+(l*ρ) • e ∈ geoDisk P a r := by
  have lb := (mul_le_mul_of_nonneg_right z.high p.le).trans_eq scale
  have tp := pos_of_mul_pos_left pass.pos (mul_pos (by linarith [z.low]) p).le
  have hr := (le_mul_of_one_le_left p.le dp).trans dr
  obtain ⟨w,wp,wu,g⟩ := fr.stop G pass eq (p.trans cl.strict) de dj
  let a' := w/ρ
  have ap : 0 ≤ a' := div_nonneg wp p.le
  have au : a' ≤ R := (div_le_iff₀ p).mpr (by rwa [scale])
  have aw : a'*ρ = w := div_mul_cancel₀ _ p.ne'
  let d' := Real.sqrt ((t*x-a'*X m j)^2+(t*y-a'*Y m σ j)^2)
  have cost : d P a q-r ≤ (-1-d'+a'*⟪v,j⟫)*ρ := by
    rw [← aw,dist_scaled fr.hm fr.sign xe ye p] at g
    unfold d'
    linarith only [eq,G.meet,hs,g]
  rcases le_or_gt 1 t with lt|lt
  · apply long_scaled G cl p (p.le.trans hr) loss z.low lb pass lt
    linarith only [cost,mul_le_mul_of_nonneg_right (z.leftLong.bound (d:=d') tp ap au rfl) p.le]
  have direct := direct_cost G pass eq hs
  have ip : l*⟪v,e⟫ = X m v*x + Y m σ v*y := by
    rw [dot fr.hm fr.sign,← xe,← ye];ring
  rw [ip] at direct
  rcases z.leftShort with A|⟨n,small⟩|⟨n,small⟩
  · obtain ⟨M,mp,me,mb⟩ := A.budget (d:=d') z.len dp tp lt.le ap au rfl
    apply short_scaled G cl p miss z.low lb pass tp lt.le dp dr db mp _ mb
    linarith only [cost,mul_le_mul_of_nonneg_right me p.le]
  · apply short_scaled G cl p miss z.low lb pass tp lt.le dp dr db zero_le_one _ (flat_budget small t)
    linarith only [direct,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n tp.le) p.le]
  apply short_scaled G cl p miss z.low lb pass tp lt.le (le_refl 1)
    (by rwa [one_mul]) (by rw [one_mul];exact cl.strict.le) (sub_nonneg.mpr lt.le) _
    (thin_budget small tp lt.le)
  linarith only [direct,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left n tp.le) p.le]

theorem right_hit (fr : Frame P o m v j σ B ρ k)
    (z : Spot R (X m j) (Y m σ j) ⟪v,j⟫ (X m v) (Y m σ v) D l x y)
    (xe : l*X m e = x) (ye : l*Y m σ e = y)
    (cl : Clearance P o ρ B) (p : 0 < ρ) (scale : R*ρ = B)
    (dp : 1 ≤ D) (dr : D*ρ ≤ r) (db : D*ρ ≤ B)
    (hs : d P o b-s = ρ) (miss : 0 < d P o a-r) (loss : d P o a-r ≤ ρ)
    (G : Sweep P o a b u (-m) r s F f) (fan : InFan u (-m) e)
    (pass : Passage P o q e (t*(l*ρ))) (eq : d P a q+d P b q = d P a b) :
    o+(l*ρ) • e ∈ geoDisk P a r := by
  have lb := (mul_le_mul_of_nonneg_right z.high p.le).trans_eq scale
  have lp : 0 < l := by linarith [z.low]
  have tp := pos_of_mul_pos_left pass.pos (mul_pos lp p).le
  have hr := p.le.trans ((le_mul_of_one_le_left p.le dp).trans dr)
  have ex : 0 ≤ X m e := nonneg_of_mul_nonneg_right (xe.symm ▸ z.xl) lp
  have ey : 0 < Y m σ e := pos_of_mul_pos_right (ye.symm ▸ z.yp) lp.le
  have direct := direct_cost G pass eq hs
  rw [inner_neg_left,real_inner_comm e m] at direct
  have bound : d P a q ≤ r-ρ-X m e*(t*(l*ρ)) := by
    unfold X;linarith only [direct]
  rcases le_or_gt t 1 with lt|lt
  · rcases z.rightShort with short|short
    · apply Right.small G cl p hr miss pass (mul_le_of_le_one_left (mul_pos lp p).le lt) lb ex bound
      rw [← xe] at short
      linarith only [mul_le_mul_of_nonneg_right short p.le]
    apply short_scaled G cl p miss z.low lb pass tp lt dp dr db zero_le_one _ (flat_budget short t)
    linarith only [bound,mul_nonneg ex pass.pos.le]
  have large := lt_mul_of_one_lt_left (mul_pos lp p) lt
  rcases z.rightLong with one|⟨sp,aim⟩
  · apply long_scaled G cl p hr loss z.low lb pass lt.le
    have one' : l*⟪e,m⟫ = 1 := xe.trans one
    rw [mul_neg,one'] at direct
    linarith only [direct,p]
  have order : X m e*Y m σ j ≤ Y m σ e*X m j := by
    apply le_of_mul_le_mul_left _ lp
    rw [← mul_assoc,xe,← mul_assoc,ye]
    exact z.order.le
  apply hit_large G cl p hr hs miss loss fr.hm fr.sign fr.hj fr.limit fr.cp.le sp pass.unit fan
    ex ey order lp lb scale _ pass large bound
  rw [xe,ye];exact fun _ => aim

#print axioms left_hit
#print axioms right_hit
end Piercing.Simplified

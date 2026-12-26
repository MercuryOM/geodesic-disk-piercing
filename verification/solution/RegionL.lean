import LNumbers
import GateFill
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
namespace Chart
variable {C : Chart} {o : Plane} {R : Layout}

def vertical (C : Chart) := C.s • Piercing.Basis.turn C.e
theorem vertical_dot (C : Chart) (u : Plane) : ⟪C.vertical,u⟫ = C.Yc u := by
  rw [vertical,real_inner_smul_left,real_inner_comm u _,Piercing.Basis.dot_turn,Yc]

def region (C : Chart) (o : Plane) (R : Layout) := {p : Plane |
  ‖p-o‖ ≤ C.ρ*max R.B (15/4) ∧
  ∀ w : Plane, ‖w‖ = 1 → -R.R.H ≤ C.Xc w →
    (R.R.strong = true ∨ Piercing.Long.edge R.R.H ≤ C.Yc w) →
    ⟪w,p-o⟫ ≤ C.ρ*R.B}

theorem region_convex : Convex ℝ (C.region o R) := by
  rintro x ⟨hx,px⟩ y ⟨hy,py⟩ a b ha hb sum
  have ball := (convex_closedBall o (C.ρ*max R.B (15/4)))
    (show x ∈ closedBall o (C.ρ*max R.B (15/4)) by rwa [mem_closedBall,dist_eq_norm])
    (show y ∈ closedBall o (C.ρ*max R.B (15/4)) by rwa [mem_closedBall,dist_eq_norm]) ha hb sum
  rw [mem_closedBall,dist_eq_norm] at ball
  refine ⟨ball,?_⟩
  intro w hw h k
  rw [show a • x+b • y-o = a • (x-o)+b • (y-o) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,sum,one_smul],
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left (px w hw h k) ha,
    mul_le_mul_of_nonneg_left (py w hw h k) hb,congrArg (fun t => t*(C.ρ*R.B)) sum]

theorem region_ball : closedBall o (C.ρ*R.B) ⊆ C.region o R := by
  intro x h
  rw [mem_closedBall,dist_eq_norm] at h
  refine ⟨h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) C.pos.le),?_⟩
  intro w hw _ _
  exact (real_inner_le_norm w _).trans (by rw [hw,one_mul];exact h)

theorem cut_L (row : LRow R) : C.CutBound R o (C.region o R) := by
  intro u n b t z L hu ht ht' hx hy allowed loss
  have hh := row.range.1.trans row.range.2.1
  have hb := row.range.2.2
  have bp := zero_lt_one.trans_le row.radius.1
  have pos : 0 < R.R.A := by rw [row.ratio];exact one_div_pos.mpr (by linarith)
  have xt : 0 ≤ X t := div_nonneg (by nlinarith) (by positivity)
  have yt : 0 ≤ Y t := by unfold Y;positivity
  have unit : C.Xc u^2+C.Yc u^2 = 1 := by rw [← C.norm,hu];norm_num
  have xabs : |C.Xc u| = X t := by rw [hx];cases n <;> simp [signedX,signCoord,abs_of_nonneg xt]
  have yabs : |C.Yc u| = Y t := by rw [hy];cases b <;> simp [signedY,signCoord,abs_of_nonneg yt]
  let M := max R.B (15/4)
  have bm : R.B ≤ M := le_max_left _ _
  have mp := bp.trans_le bm
  have m16 : M ≤ 16 := max_le row.radius.2.1 (by norm_num)
  have zle : z ≤ R.R.A := by
    rcases loss with h|⟨h,hz⟩
    · rw [h,row.ratio];exact (one_le_div (by linarith)).mpr (by linarith)
    simp only [row.flags.1,Bool.false_eq_true,ite_false,h,signedX,signCoord,ite_true] at hz
    exact hz.trans_le (mul_le_of_le_one_right pos.le (by linarith))
  have inv : 1/M ≤ 1/R.B := one_div_le_one_div_of_le bp bm
  have basic : 1/R.B ≤ 1.001/R.B := by gcongr;norm_num
  have bound : 1/M ≤ L ∧ L ≤ 1.001/R.B ∧
      ∀ w : Plane, ‖w‖ = 1 → -R.R.H ≤ C.Xc w →
      (R.R.strong = true ∨ Piercing.Long.edge R.R.H ≤ C.Yc w) → ⟪w,u⟫ ≤ R.B*L := by
    simp only [Layout.Allowed,row.flags.1,Bool.false_eq_true,ite_false,← hx,← hy,
      ← xabs,← yabs] at allowed
    rcases allowed with rfl|⟨_,⟨left,rfl⟩|⟨weak,rfl,alt⟩⟩
    · refine ⟨inv,basic,?_⟩
      intro w hw _ _
      rw [mul_one_div_cancel bp.ne']
      exact (real_inner_le_norm w u).trans (by rw [hw,hu,one_mul])
    · have q := norm_limit (a:=-R.R.H) (b:=R.upperX) (x:=C.Xc u) (y:=|C.Yc u|)
        (by rw [neg_sq];exact row.upX.2.2) (by rwa [sq_abs])
      refine ⟨le_max_left _ _,max_le (inv.trans basic)
        ((div_le_div_iff_of_pos_right bp).mpr q),?_⟩
      intro w hw l _
      rw [C.dot]
      apply le_trans (x_normal hh hb l left (by rw [← C.norm,hw];norm_num) unit
        row.upX.1 row.upX.2.1)
      rw [mul_comm R.B,← div_le_iff₀ bp]
      exact le_max_right _ _
    have edge : R.b0 ≤ Piercing.Long.edge R.R.H := by
      have h1 : R.R.T ≤ Real.sqrt (1-R.R.H^2) := by
        apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
        rw [Real.sq_sqrt (by nlinarith)];linarith only [row.safe.2.1]
      have h2 : Real.sqrt 3 ≤ 1.733 := by
        apply (Real.sqrt_le_iff).mpr;norm_num
      unfold Layout.b0 Piercing.Long.edge
      linarith only [h1,mul_le_mul_of_nonneg_right h2 hh]
    have down : C.Yc u ≤ 0 := by rw [hy];simpa [signedY,signCoord]
    rcases alt.symm with ⟨rfl,h,rfl⟩|rfl
    · refine ⟨le_rfl,inv.trans basic,?_⟩
      intro w hw l hw'
      have nonneg := row.upY.1.trans (edge.trans (hw'.resolve_left (by simp [weak])))
      have neg : C.Xc u ≤ 0 := by rw [hx];simpa [signedX,signCoord]
      have low : -1 ≤ C.Xc u := by nlinarith only [unit,sq_nonneg (C.Yc u)]
      rw [C.dot]
      linarith only [mul_nonpos_of_nonneg_of_nonpos nonneg down,
        mul_le_mul_of_nonpos_right l neg,mul_le_mul_of_nonneg_left low hh,h]
    have q := norm_limit (a:=R.upperY) (b:=R.b0) (x:=|C.Xc u|) (y:=C.Yc u)
      (by rw [add_comm];exact row.upY.2.2.2) (by rwa [sq_abs])
    refine ⟨le_max_left _ _,max_le (inv.trans basic)
      ((div_le_div_iff_of_pos_right bp).mpr (by rw [add_comm];exact q)),?_⟩
    intro w hw _ hw'
    have hi := edge.trans (hw'.resolve_left (by simp [weak]))
    rw [C.dot]
    apply le_trans (y_normal row.upY.1 hi down (by rw [← C.norm,hw];norm_num)
      row.upY.2.1 row.upY.2.2.1)
    rw [mul_comm R.B,← div_le_iff₀ bp,add_comm]
    exact le_max_right _ _
  obtain ⟨lo,hi,act⟩ := bound
  have lp := (one_div_pos.mpr mp).trans_le lo
  have le : 1/L ≤ M := by rw [div_le_iff₀ lp,mul_comm];exact (div_le_iff₀ mp).mp lo
  have zD : z ≤ 1/L := by
    apply zle.trans
    rw [le_div_iff₀ lp]
    apply le_of_mul_le_mul_right _ bp
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ bp).mp hi) pos.le,row.radius.2.2]
  have rp := C.pos
  refine ⟨1/L,one_div_pos.mpr lp,le.trans m16,zD,by simp,?_,?_⟩
  · rw [add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left le rp.le
  intro w hw hw' q
  rw [add_sub_cancel_left,real_inner_smul_right,mul_assoc,one_div]
  apply mul_le_mul_of_nonneg_left _ rp.le
  rw [inv_mul_le_iff₀ lp,mul_comm];exact act w hw hw' q

#print axioms cut_L
end Chart
end Piercing.Simplified

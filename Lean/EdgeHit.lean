import EdgeRay
import WallProbe
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B l D Z σ : ℝ} {F : Plane → Plane} {u v w j : Plane}

theorem side_hit (g : Minimum P C R o ρ) (rad : Radial P o F)
    (cl : Clearance P o ρ B) (hu : u ∈ activeSet P C R o ρ F)
    (hv : v ∈ activeSet P C R o ρ F) (hk : 0 < gapK u v) (hk1 : gapK u v < 0.13)
    (dot : ⟪u,v⟫ = 2*(gapK u v)^2-1)
    (det : det2 u v = σ*(2*gapK u v*Real.sqrt (1-(gapK u v)^2)))
    (sg : σ=1 ∨ σ= -1) (hj : ‖j‖ = 1) (cut : CutRay P o j Z)
    (side : InFan (-u) v j) (hl : 0 < l) (hb : l ≤ B) (hZ : ρ ≤ Z)
    (h4 : Z ≤ 4*ρ) (eq : l^2 = ρ*Z)
    (hR : ∀ i, 0 < d P o (C i)-R i → D ≤ R i)
    (hD : D ≤ B) (test : Test ρ l l Z D) : GapPoint P C R o F u v := by
  let c := ρ/l
  have hp := g.positive
  have cp : 0 < c := div_pos hp hl
  have hc : 1/2 ≤ c := by
    apply (le_div_iff₀ hl).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h4 hp.le,eq,hp,hl]
  have c1 : c ≤ 1 := by
    apply (div_le_one hl).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hZ hp.le,eq,hp,hl]
  have hcost : Z*c^2 = ρ := by
    unfold c
    have := hp.trans_le hZ; rw [div_pow,eq];field_simp
  have hZc : Z*c = l := by
    unfold c
    rw [← mul_div_assoc,div_eq_iff hl.ne']
    linarith only [eq]
  have H := g.directions rad
  have h1 := H.units _ hu
  have h2 := H.units _ hv
  have ys : 0 < 1-(gapK u v)^2 := by nlinarith only [hk,hk1]
  have y := Real.sqrt_pos.mpr ys
  let t := Real.sqrt (1-c^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have norm : c^2+t^2 = 1 := by
    unfold t
    rw [Real.sq_sqrt (by nlinarith only [cp,c1])];ring
  have far : c*(1-2*(gapK u v)^2)-t*(2*gapK u v*Real.sqrt (1-(gapK u v)^2)) ≤ -(-c) := by
    linarith only [mul_nonneg ht (mul_pos hk y).le,mul_nonneg cp.le (sq_nonneg (gapK u v))]
  obtain ⟨e,W⟩ := Mid.build_wing h1 h2 det dot sg hk (by linarith) y (Real.sq_sqrt ys.le)
    cp ht norm far (le_refl _)
  have dv : ⟪u,v⟫ ≤ 0 := by nlinarith only [dot,hk,hk1]
  have guard := side_guard h1 h2 hj dv side W hc cut hcost.le
  obtain ⟨fan,top,_⟩ := side_fan h1 hj dv side W hc
  have vis : Visible P o (o+l • e) := see cl (by rw [dist_self];linarith)
    ((raydist W.unit hl.le).trans_le hb)
  have clip : Clip P o e (ρ/c) l := by
    have ce : ρ/c = l := by unfold c; field_simp
    rw [ce]
    exact ⟨hl.le,le_rfl,vis,fun _ _ a _ => a⟩
  refine ⟨_,by simpa using vis end_mem,?_⟩
  intro i x hz hx ex fx
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb'⟩ := hv
  obtain ⟨f,G⟩ := ha.target_sweep g rad hz hx ex
  obtain ⟨f',K⟩ := hb'.target_sweep g rad hz hx ex
  have hi := g.bound i
  rw [d_symm] at hi
  have hr := hp.le.trans (g.radii i)
  have choice : (det2 x u ≠ 0 ∧ InFan x u e) ∨ (det2 x v ≠ 0 ∧ InFan x v e) := by
    rcases sg with rfl|rfl
    · exact guarded_choice h1 h2 hx (by rw [det];positivity) G.not_antipodal K.not_antipodal fx W.fan
    exact (guarded_choice h2 h1 hx (by rw [det_flip,det,neg_one_mul,neg_neg];positivity)
      K.not_antipodal G.not_antipodal fx.swap W.fan.swap).symm
  rcases choice with h|h
  · exact G.guarded hp hr hi ha.1 h.1 W.unit h.2 cp c1 (by rw [W.near];linarith)
      (guard_direct W.unit hp cp c1 (by rw [W.near,neg_neg])) clip hz
  exact dual_hit K cl hr hi hb'.1 h.1 W.unit h.2 hj fan (.inr (left_ne_zero_of_mul W.transverse.ne))
    cut ((mul_le_mul_of_nonneg_left top (hp.le.trans hZ)).trans_eq hZc) hl hb guard hz (hR i hz) hD test

#print axioms side_hit
end Piercing.Long


import FixSound
import ProjectionSign
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Fix
open Cap (vec Tri Safe Shape)
open Grid (base_pos)

def X (m a : Plane) := M*⟪a,m⟫
def Y (m : Plane) (σ : ℝ) (a : Plane) := M*(σ*det2 m a)
def site (r : Row) (m : Plane) (σ : ℝ) (i : Fin 4) :=
  vec m (r.site i).1 (σ*(r.site i).2)

variable {P : Set Plane} {o m a z : Plane} {σ b c t k ρ B q l : ℝ} {r : Row}
theorem abs_y (m a : Plane) (hs : |σ| = 1) : |Y m σ a| = M*|det2 m a| := by
  rw [Y,abs_mul,abs_of_pos base_pos,abs_mul,hs,one_mul]

theorem site_sq (hm : ‖m‖ = 1) (hs : |σ| = 1) (i : Fin 4) :
    ‖site r m σ i‖^2 = ((r.site i).1:ℝ)^2+((r.site i).2:ℝ)^2 := by
  rw [site,vec,Grid.norm_pair hm,mul_pow,← sq_abs σ,hs,one_pow,one_mul]

theorem hit_site (hm : ‖m‖ = 1) (hs : |σ| = 1) (ha : ‖a‖ = 1)
    {d R : ℝ} (hr : 0 ≤ R) (h : Hit r (X m a) (Y m σ a) d R) :
    ∃ i, dist (d • a) (site r m σ i) ≤ R := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,Grid.accept_dist ha hr ?_ (site_sq hm hs i) h⟩
  rw [site,vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,Grid.dot_turn,X,Y]
  ring

theorem in_tri (h : Shape k c t b) (hm : ‖m‖ = 1) (hp : 0 < ρ) (hz : ‖z‖ ≤ 3*ρ) :
    z ∈ Tri m ρ k c t b := by
  have g {u : Plane} (hu : ‖u‖ = 1) : ⟪u,z⟫ ≤ b*ρ := by
    have hh := real_inner_le_norm u z
    rw [hu,one_mul] at hh
    exact hh.trans (hz.trans (mul_le_mul_of_nonneg_right h.rad hp.le))
  refine ⟨?_,g (Cap.unit hm (by rw [neg_sq,add_comm];exact h.norm)),
    g (Cap.unit hm (by rw [add_comm];exact h.norm))⟩
  have e := real_inner_le_norm ((-k) • m) z
  have hk : 0 ≤ k := by linarith only [h.lo]
  rw [norm_smul,hm,mul_one,Real.norm_eq_abs,abs_neg,abs_of_nonneg hk] at e
  linarith only [e,mul_le_mul_of_nonneg_left hz hk,mul_le_mul_of_nonneg_right h.hi.le hp.le]

theorem site_in (h : Shape k c t b) (hm : ‖m‖ = 1) (hp : 0 < ρ)
    (hs : |σ| = 1) (hq : 0 < q) (eq : q*ρ = M) (v : Verified r) (i : Fin 4) :
    q⁻¹ • site r m σ i ∈ Tri m ρ k c t b := by
  apply in_tri h hm hp
  obtain ⟨_,_,v⟩ := v
  rw [certified,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  have hv : ((r.site i).1:ℝ)^2+((r.site i).2:ℝ)^2 ≤ (3*M)^2 := by unfold M;exact_mod_cast v.1.1 i
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),inv_mul_le_iff₀ hq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [site_sq hm hs]
  simpa only [mul_left_comm q (3:ℝ),eq] using hv

theorem prefix_in (hs : |σ| = 1) (h : Shape k c t b) (hq : 0 < q) (eq : q*ρ = M)
    (reach : Reach k c t b (X m a) (Y m σ a) B)
    (hl : 0 ≤ l) (hlb : q*l ≤ B) : l • a ∈ Tri m ρ k c t b := by
  have bp := base_pos.trans_le reach.1
  have hp : 0 < ρ := pos_of_mul_pos_right (eq.trans_gt base_pos) hq.le
  have transfer {u : Plane} {d : ℝ} (hd : 0 < d)
      (bound : B*(M*⟪u,a⟫) ≤ d*M^2) : ⟪u,l • a⟫ ≤ d*ρ := by
    rw [real_inner_smul_right]
    rcases le_total 0 ⟪u,a⟫ with j|j
    · apply le_of_mul_le_mul_left _ (mul_pos hq base_pos)
      have e := congrArg (fun x => d*M*x) eq
      linarith only [bound,e,mul_le_mul_of_nonneg_right hlb (mul_nonneg base_pos.le j)]
    exact (mul_nonpos_of_nonneg_of_nonpos hl j).trans (mul_pos hd hp).le
  have front (z : ℝ) (hz : |z|=c) : ⟪vec m t z,l • a⟫ ≤ b*ρ := by
    apply transfer (by linarith only [h.rad])
    have lo : z*det2 m a ≤ c*|det2 m a| := by
      simpa only [abs_mul,hz] using le_abs_self (z*det2 m a)
    have p := reach.2.2
    rw [X,abs_y _ _ hs] at p
    rw [vec,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm a m,real_inner_comm a (Grid.turn m),Grid.dot_turn]
    linarith only [p,mul_le_mul_of_nonneg_left lo (mul_pos bp base_pos).le]
  have hc : 0 ≤ c := by linarith only [h.low]
  refine ⟨?_,front _ (by rw [abs_neg,abs_of_nonneg hc]),front _ (abs_of_nonneg hc)⟩
  rw [← one_mul ρ]
  apply transfer zero_lt_one
  have le := reach.2.1
  rw [X] at le
  rw [real_inner_smul_left,real_inner_comm a m]
  linarith only [le]

end Piercing.Fix


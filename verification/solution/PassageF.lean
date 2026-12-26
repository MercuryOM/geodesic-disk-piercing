import Rear
import ApplyF
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {P : Set Plane} {o a b u v e : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {ρ B r s : ℝ}

theorem guard_F (H : Sweep P o a b u v r s F f)
    (hρ : 0 < ρ) (hr : 4/3*ρ ≤ r) (hz : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hf : InFan u v e)
    (hk : ⟪v,e⟫ ≤ 0) (guard : Guard P o e v ρ 0.4)
    (hp : 0 < d P o a-r) (ball : closedBall o B ⊆ P) (big : 3*ρ ≤ B) :
    o+(2.5*ρ) • e ∈ geoDisk P a r := by
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := H.closed_crossing hd he hf
  have hq' : Passage P o q e t := ⟨hq,he,ht,hv,eq⟩
  let l := 2.5*ρ
  have pos : 0 < l := by unfold l;positivity
  have ray : F q = (t/l) • ((2.5*ρ) • e) := by
    rw [hq'.image H.radial,smul_smul,show 2.5*ρ=l from rfl,div_mul_cancel₀ _ pos.ne']
  have size : ‖(2.5*ρ) • e‖ = l := by
    rw [norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos pos]
  have hi : l ≤ B := by unfold l;linarith
  rcases le_total t l with h|h
  · have R := H.radial.project H.region H.base H.right hq H.unitV H.dirV
    rw [hq'.image H.radial,real_inner_smul_right] at R
    have le : d P a q ≤ r-ρ := by
      linarith only [heq,H.meet,R,hs,mul_nonpos_of_nonneg_of_nonpos ht.le hk]
    refine short_path H.region H.base H.left hq ball H.radial ?_ ?_
      (div_pos ht pos) ((div_le_one pos).mpr h) (sub_pos.mp hp)
      (show 0 < 4/3*ρ by positivity) hr (by linarith) hρ.le le ?_
    · rw [dist_comm,dist_eq_norm,add_sub_cancel_left,size];exact hi
    · rw [add_sub_cancel_left];exact ray
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,size]
    have low := mul_nonneg (sq_nonneg ρ) (sq_nonneg (t/l-1/2))
    change (2.5*ρ)^2*(t/l)*(1-t/l) ≤ _
    linarith only [low,sq_nonneg ρ]
  apply long_path H.region H.base H.left hq ball H.radial (size.trans_le hi)
    (pos.trans_eq size.symm) ray ((one_le_div pos).mpr h) (by linarith)
    (show d P a o-r ≤ ρ by rw [d_symm];exact hz)
  have ok := H.guard hs hq' heq guard
  have id : t/l*ρ = 0.4*t := by unfold l;field_simp;ring
  linarith only [ok,id]

variable {ι : Type} {c : ι → Plane} {r' : ι → ℝ} {w : Plane}
theorem common_F (s : Supported P c r' o ρ B F u v w) (hk : 1/4 ≤ gapK u v)
    (big : 3*ρ ≤ B) (plan : PlanGap P o u v ρ) : GapPoint P c r' o F u v := by
  obtain ⟨e,t,he,ef,rfl,_,hu,hv,gu,gv⟩ := plan
  have m := s.minimum
  have pos := m.positive
  obtain ⟨i,hi⟩ := s.first
  obtain ⟨j,hj⟩ := s.second
  refine ⟨o+(2.5*ρ) • e,s.clearance.inner ?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2.5*ρ)]
    linarith
  intro l x h hx dir fan
  obtain ⟨f,H⟩ := hi.target_sweep m s.radial h hx dir
  obtain ⟨f',H'⟩ := hj.target_sweep m s.radial h hx dir
  have dp := (pos.trans_le (m.radii l)).trans (sub_pos.mp h)
  have cmp := target_rate s (i:=l) ⟨sub_pos.mp h,x,hx,dir,fan⟩
  have hr : 4/3*ρ ≤ r' l := by
    linarith only [(le_div_iff₀ dp).mp (hk.trans cmp),h]
  have cap := m.bound l
  rw [d_symm] at cap
  rcases guarded_choice hi.2.1 hj.2.1 hx s.surrounds.1 H.not_antipodal H'.not_antipodal fan ef
    with p|p
  · exact guard_F H pos hr cap hi.1 p.1 he p.2 hu gu h s.clearance.inner big
  exact guard_F H' pos hr cap hj.1 p.1 he p.2 hv gv h s.clearance.inner big

#print axioms common_F
end Piercing.Simplified

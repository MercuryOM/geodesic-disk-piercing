import Perturb
open Set Filter NormedSpace
open scoped Topology RealInnerProductSpace
namespace Piercing

def Filled (P : Set Plane) (o u v : Plane) (B : ℝ) :=
  ∀ x, InFan u v x → ‖x‖ ≤ B → o+x ∈ P

variable {P : Set Plane} {o u v x y : Plane} {B : ℝ}

theorem Filled.see (h : Filled P o u v B) (fx : InFan u v x) (fy : InFan u v y)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : Visible P (o+x) (o+y) := by
  intro t ht
  have e : linePt (o+x) (o+y) t = o+((1-t) • x + t • y) := by unfold linePt; module
  rw [e]
  apply h _ (fx.mix fy (sub_nonneg.mpr ht.2) ht.1)
  have h1 : x ∈ Metric.closedBall (0:Plane) B := by simpa using hx
  have h2 : y ∈ Metric.closedBall (0:Plane) B := by simpa using hy
  simpa using (convex_closedBall (0:Plane) B) h1 h2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

theorem fan_transverse (hd : 0 < det2 u v) (hx : x ≠ 0) (fx : InFan u v x) :
    det2 x u ≠ 0 ∨ det2 x v ≠ 0 := by
  by_contra! hn
  obtain ⟨a,b,_,_,rfl⟩ := fx
  obtain ⟨h1,h2⟩ := hn
  rw [det_flip,det_mix,det_same,mul_zero,zero_add,neg_eq_zero] at h1
  rw [det_flip,det_mix,det_same,mul_zero,add_zero,neg_eq_zero,det_flip v u] at h2
  have hb := (mul_eq_zero.mp h1).resolve_right hd.ne'
  have ha := (mul_eq_zero.mp h2).resolve_right (neg_ne_zero.mpr hd.ne')
  simp [ha,hb] at hx

theorem Sweep.sector {c b : Plane} {F : Plane → Plane} {f : ℝ → Plane} {r s ρ : ℝ}
    (H : Sweep P o c b u v r s F f) (hρ : 0 < ρ)
    (hc : d P o c - r = ρ) (hb : d P o b - s = ρ) (hd : 0 < det2 u v) :
    ρ < 2*ρ/‖u+v‖ ∧ Filled P o u v (2*ρ/‖u+v‖) := by
  obtain ⟨V,hV⟩ := corners_exist H.region
  have hn : u ≠ v := by rintro rfl; simp at hd
  obtain ⟨hpos,hfill⟩ := H.support_arc hρ hc hb hn hV
  refine ⟨hpos,?_⟩
  intro x fx hB
  by_cases hx : x = 0
  · simpa [hx] using H.base
  obtain ⟨w,hw,fw,ht⟩ : ∃ w, ‖w‖ = 1 ∧ InFan u v w ∧ det2 x w ≠ 0 := by
    rcases fan_transverse hd hx fx with a|a
    · exact ⟨u,H.unitU,InFan.left _ _,a⟩
    · exact ⟨v,H.unitV,InFan.right _ _,a⟩
  have ev := perturb_ordinary hV.1 o hw ht
  have he : Tendsto (fun t : ℝ => o + ‖x‖ • normalize (x+t • w))
      (𝓝[>] 0) (𝓝 (o+x)) := by
    simpa only [norm_smul_normalize] using
      (tendsto_const_nhds (x := o)).add ((perturb_limit hx w).const_smul ‖x‖)
  apply H.region.1.isClosed.mem_of_tendsto he
  filter_upwards [ev,self_mem_nhdsWithin] with t he' ht'
  have hm : InFan u v (x+t • w) := by simpa using fx.mix fw zero_le_one (le_of_lt ht')
  have hn' : x+t • w ≠ 0 := by
    intro h
    have e : x = -t • w := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h
    apply ht
    rw [e,det_smul_l,det_same,mul_zero]
  have hu := norm_normalize hn'
  have hf : InFan u v (normalize (x+t • w)) := hm.smul (inv_nonneg.mpr (norm_nonneg _))
  have hne : normalize (x+t • w) ≠ 0 := by intro h; simp [h] at hu
  obtain ⟨hl,hr⟩ := (fan_iff hd).mp hf
  exact hfill _ hu he' (fan_positive H.unitU H.unitV H.not_antipodal hf hne)
    (by rw [det_flip];exact neg_nonpos.mpr hl) hr _ (norm_nonneg _) hB

#print axioms Filled.see
#print axioms Sweep.sector
end Piercing

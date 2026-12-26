import Directions
import Sector
open Set
namespace Piercing

def Contact {ι : Type} (P : Set Plane) (c : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) (i : ι) (u : Plane) :=
  d P o (c i) - R i = ρ ∧ ‖u‖ = 1 ∧ F (c i) = d P o (c i) • u

def activeSet {ι : Type} (P : Set Plane) (c : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) : Set Plane :=
  {u | ∃ i, Contact P c R o ρ F i u}

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ : ℝ} {F : Plane → Plane} {i j : ι} {u v : Plane}

theorem Contact.pos (hi : Contact P c R o ρ F i u) (m : Minimum P c R o ρ) :
    0 < d P o (c i) := by linarith [m.positive,m.radii i,hi.1]

theorem Contact.sweep (hi : Contact P c R o ρ F i u) (hj : Contact P c R o ρ F j v)
    (m : Minimum P c R o ρ) (hF : Radial P o F) :
    ∃ f, Sweep P o (c i) (c j) u v (R i) (R j) F f := by
  obtain ⟨f,hf⟩ := exists_geodesic m.region (m.centers i) (m.centers j)
  exact ⟨f,m.region,m.origin,m.centers i,m.centers j,hF,hf,hi.2.1,hj.2.1,
    hi.2.2,hj.2.2,m.pairs i j,by rw [hi.1,hj.1];exact add_pos m.positive m.positive⟩

theorem Minimum.directions (m : Minimum P c R o ρ) (hF : Radial P o F) :
    Directions (activeSet P c R o ρ F) := by
  constructor
  · rintro w ⟨k,hk⟩
    exact hk.2.1
  · rintro a ⟨k,hk⟩ b ⟨l,hl⟩
    obtain ⟨f,hf⟩ := hk.sweep hl m hF
    exact hf.not_antipodal

theorem Minimum.finite_active [Finite ι] (m : Minimum P c R o ρ) (F : Plane → Plane) :
    (activeSet P c R o ρ F).Finite := by
  apply (finite_range (fun i => (d P o (c i))⁻¹ • F (c i))).subset
  rintro a ⟨k,hk⟩
  exact ⟨k,by dsimp only; rw [hk.2.2,inv_smul_smul₀ (hk.pos m).ne']⟩

theorem Minimum.closed_fan (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hu : u ∈ activeSet P c R o ρ F) (hv : v ∈ activeSet P c R o ρ F)
    (hd : 0 < det2 u v) :
    ρ < 2*ρ/‖u+v‖ ∧ Filled P o u v (2*ρ/‖u+v‖) := by
  obtain ⟨k,hk⟩ := hu
  obtain ⟨l,hl⟩ := hv
  obtain ⟨f,h⟩ := hk.sweep hl m hF
  exact h.sector m.positive hk.1 hl.1 hd

/-- The contact ray is followed for a positive distance even at a reflex vertex. -/
theorem Contact.prefix (hi : Contact P c R o ρ F i u) (m : Minimum P c R o ρ)
    (hF : Radial P o F) : ∃ k > (0:ℝ), ∀ b : ℝ, 0 ≤ b → b ≤ k →
      o + b • u ∈ P ∧ d P (c i) (o + b • u) + b = d P o (c i) := by
  have hd := hi.pos m
  have hn : c i ≠ o := by
    intro h
    rw [h,d_self m.origin] at hd
    exact lt_irrefl _ hd
  obtain ⟨w,hw⟩ := step_exists m.region m.origin (m.centers i) hn
  have hk := dist_pos.mpr hw.ne.symm
  have he : unitDir o w = u := by
    apply smul_right_injective Plane hd.ne'
    exact (hF.along _ (m.centers i) _ hw).symm.trans hi.2.2
  have he' : w-o = dist o w • u := by rw [← he,dir_mul hw.ne]
  refine ⟨dist o w,hk,?_⟩
  intro b hb hb'
  have ht : b / dist o w ∈ timeSet := ⟨div_nonneg hb hk.le,(div_le_one hk).mpr hb'⟩
  obtain ⟨hm,heq⟩ := trim_step m.region m.origin (m.centers i) hw ht
  have e : linePt o w (b/dist o w) = o + b • u := by
    rw [linePt,he',smul_smul,div_mul_cancel₀ _ hk.ne']
  have hseg := line_between o w ht
  have hvis : Visible P o (linePt o w (b/dist o w)) :=
    visible_iff.mpr (((convex_segment o w).segment_subset (left_mem_segment ℝ _ _)
      hseg.mem_segment).trans (visible_iff.mp hw.vis))
  rw [e] at hm hvis
  unfold way at heq
  rw [e,hvis.eq_dist,dist_comm o,dist_eq_norm,add_sub_cancel_left,norm_smul,hi.2.1,
    mul_one,Real.norm_eq_abs,abs_of_nonneg hb,d_symm P (o+b • u),add_comm] at heq
  exact ⟨hm,heq⟩

theorem Minimum.small_fan (m : Minimum P c R o ρ) (hF : Radial P o F)
    (hu : u ∈ activeSet P c R o ρ F) (hv : v ∈ activeSet P c R o ρ F)
    (hd : u = v ∨ 0 < det2 u v) : ∃ B > (0:ℝ), Filled P o u v B := by
  rcases hd with rfl|hd
  · obtain ⟨j,hj⟩ := hu
    obtain ⟨k,hk,h⟩ := hj.prefix m hF
    refine ⟨k,hk,?_⟩
    rintro _ ⟨a,b,ha,hb,rfl⟩ he
    rw [← add_smul,norm_smul,hj.2.1,mul_one,Real.norm_eq_abs,abs_of_nonneg (add_nonneg ha hb)] at he
    rw [← add_smul]
    exact (h _ (add_nonneg ha hb) he).1
  obtain ⟨a,b⟩ := m.closed_fan hF hu hv hd
  exact ⟨_,m.positive.trans a,b⟩

#print axioms Minimum.directions
#print axioms Contact.prefix
#print axioms Minimum.small_fan
end Piercing


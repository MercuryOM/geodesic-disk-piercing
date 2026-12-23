import Clearance
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {i : ι} {u : Plane}

theorem Contact.tangent (hi : Contact P c R o ρ F i u) (m : Minimum P c R o ρ)
    (hF : Radial P o F) (hb : Clearance P o ρ B) :
    geoDisk P o ρ ∩ geoDisk P (c i) (R i) = {o + ρ • u} := by
  have h1 : ρ ≤ d P o (c i) := by linarith [hi.1,m.radii i,m.positive]
  have hin : ∀ a : ℝ, 0 ≤ a → a < ρ → o+a • u ∈ interior P := by
    intro a ha h
    apply hb.open_ball
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,
      hi.2.1,mul_one]
    exact h.trans hb.strict
  obtain ⟨hp,hp1,hp2⟩ := hF.truncate m.region m.origin (m.centers i) hi.2.2 m.positive h1 hin
  have hr := m.positive.le.trans (m.radii i)
  ext x
  rw [mem_inter_iff,disk_iff m.region m.origin m.positive.le,disk_iff m.region (m.centers i) hr,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx,e⟩,_,f⟩
    rw [d_symm] at f
    have h := d_triangle m.region m.origin hx (m.centers i)
    apply unique_at m.region m.origin _ (m.centers i) x hx _ hp
    · linarith only [h,hi.1,e,f]
    · rw [hp1,hp2]
    · linarith only [h,hi.1,e,f,hp1]
  · rintro rfl
    refine ⟨⟨hp,hp1.le⟩,hp,?_⟩
    rw [d_symm]
    linarith only [hp2,hi.1]

structure Supported (P : Set Plane) (c : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ B : ℝ) (F : Plane → Plane) (u v w : Plane) : Prop where
  minimum : Minimum P c R o ρ
  radial : Radial P o F
  clearance : Clearance P o ρ B
  first : u ∈ activeSet P c R o ρ F
  second : v ∈ activeSet P c R o ρ F
  third : w ∈ activeSet P c R o ρ F
  surrounds : Surround u v w

theorem Minimum.supported [Finite ι] (m : Minimum P c R o ρ) :
    ∃ B F u v w, Supported P c R o ρ B F u v w := by
  obtain ⟨F,hF,_⟩ := radial_map m.region m.origin
  obtain ⟨u,hu,v,hv,w,hw,hs⟩ := m.three hF
  obtain ⟨b,hb,h⟩ := m.buffer hF hu hv hw hs
  obtain ⟨B,hB⟩ := clearance_of_buffer m.region m.origin hb h
  exact ⟨B,F,u,v,w,m,hF,hB,hu,hv,hw,hs⟩

def SupportedCore : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane}, Supported P c R o ρ B F u v w →
      Pierces (fun i => geoDisk P (c i) (R i)) P 4

theorem exact_iff_supported : ExactFour ↔ SupportedCore := by
  rw [exact_iff_core]
  constructor
  · intro h ι _ P c R o ρ B F u v w s
    exact h s.minimum
  · intro h ι _ P c R o ρ m
    obtain ⟨_,_,_,_,_,s⟩ := m.supported
    exact h s

theorem Minimum.disjoint_boundary [Finite ι] (m : Minimum P c R o ρ) :
    Disjoint (geoDisk P o ρ) (frontier P) := by
  obtain ⟨b,hb⟩ := m.clearance
  rw [hb.disk m.region m.origin m.positive.le hb.strict.le]
  exact disjoint_interior_frontier.mono_left
    ((closedBall_subset_ball hb.strict).trans hb.open_ball)

#print axioms Contact.tangent
#print axioms Minimum.disjoint_boundary
#print axioms Minimum.supported
#print axioms exact_iff_supported
end Piercing

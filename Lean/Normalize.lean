import Local
import Target
open Set
noncomputable section
namespace Piercing
variable {P : Set Plane} {x y z : Plane} {r s : ℝ}

theorem pair_criterion (hp : SimpleRegion P) (hx : x ∈ P) (hy : y ∈ P)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (geoDisk P x r ∩ geoDisk P y s).Nonempty ↔ d P x y ≤ r+s := by
  constructor
  · rintro ⟨p,h1,h2⟩
    obtain ⟨hm,ha⟩ := (disk_iff hp hx hr).mp h1
    have hb := ((disk_iff hp hy hs).mp h2).2
    rw [d_symm] at hb
    exact (d_triangle hp hx hm hy).trans (add_le_add ha hb)
  intro h
  by_cases he : d P x y ≤ r
  · exact ⟨y,(disk_iff hp hx hr).mpr ⟨hy,he⟩,
      (disk_iff hp hy hs).mpr ⟨hy,by rw [d_self hy]; exact hs⟩⟩
  have hl := lt_of_not_ge he
  have hd := hr.trans_lt hl
  let t := r / d P x y
  have ht : t ∈ timeSet := ⟨div_nonneg hr hd.le,(div_le_one hd).mpr hl.le⟩
  obtain ⟨f,hf⟩ := exists_geodesic hp hx hy
  refine ⟨f t,(disk_iff hp hx hr).mpr ⟨hf.inside ht,?_⟩,
    (disk_iff hp hy hs).mpr ⟨hf.inside ht,?_⟩⟩
  · have h1 := hf.proportional 0 start_mem t ht
    rw [hf.start,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1] at h1
    rw [h1,mul_div_cancel₀ _ hd.ne']
  · have h1 := hf.proportional 1 end_mem t ht
    rw [hf.finish,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2),mul_sub,mul_one] at h1
    rw [h1,mul_div_cancel₀ _ hd.ne']
    linarith

/-- A scale-free minimizer. No direction, support count or interior assumption. -/
structure Minimum {ι : Type} (P : Set Plane) (c : ι → Plane) (r : ι → ℝ)
    (o : Plane) (ρ : ℝ) : Prop where
  region : SimpleRegion P
  centers : ∀ i, c i ∈ P
  origin : o ∈ P
  positive : 0 < ρ
  radii : ∀ i, ρ ≤ r i
  pairs : ∀ i j, d P (c i) (c j) ≤ r i + r j
  bound : ∀ i, d P (c i) o - r i ≤ ρ
  minimal : ∀ p ∈ P, ∃ i, ρ ≤ d P (c i) p - r i

theorem Minimum.tight {ι : Type} {c : ι → Plane} {R : ι → ℝ} {o : Plane} {ρ : ℝ}
    (h : Minimum P c R o ρ) : ∃ i, d P (c i) o - R i = ρ := by
  obtain ⟨i,hi⟩ := h.minimal o h.origin
  exact ⟨i, (h.bound i).antisymm hi⟩

theorem minimize {ι : Type} [Finite ι] (hp : SimpleRegion P)
    (c : ι → Plane) (R : ι → ℝ) (hc : ∀ i, c i ∈ P) (hr : ∀ i, 0 ≤ R i)
    (hm : meetAll (fun i => geoDisk P (c i) (R i)))
    (hn : ¬ ∃ p ∈ P, ∀ i, p ∈ geoDisk P (c i) (R i)) :
    ∃ o ρ, Minimum P c R o ρ := by
  have hP : P.Nonempty := hp.2.1.mono interior_subset
  have hi : Nonempty ι := by
    by_contra h
    exact hn ⟨_,hP.choose_spec,fun i => (h ⟨i⟩).elim⟩
  let _ := Fintype.ofFinite ι
  let v (i : ι) (p : Plane) := d P (c i) p - R i
  let F (p : Plane) := Finset.univ.sup' Finset.univ_nonempty (fun i => v i p)
  have hf : ContinuousOn F P := ContinuousOn.finset_sup'_apply (f := v)
    Finset.univ_nonempty (fun i _ => (continuous_distance hp (hc i)).sub continuousOn_const)
  obtain ⟨o,ho,ho'⟩ := hp.1.exists_isMinOn hP hf
  have hb (i : ι) : d P (c i) o - R i ≤ F o :=
    Finset.le_sup' (fun j => v j o) (Finset.mem_univ i)
  have hm' (p : Plane) (h : p ∈ P) : ∃ i, F o ≤ d P (c i) p - R i := by
    obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => v i p)
    exact ⟨i,(show F o ≤ F p from ho' h).trans_eq he⟩
  have pos : 0 < F o := by
    by_contra! h
    refine hn ⟨o,ho,fun i => (disk_iff hp (hc i) (hr i)).mpr ⟨ho,?_⟩⟩
    linarith [hb i]
  have pairs (i j : ι) := (pair_criterion hp (hc i) (hc j) (hr i) (hr j)).mp (hm i j)
  refine ⟨o,F o,hp,hc,ho,pos,?_,pairs,hb,hm'⟩
  intro i
  obtain ⟨j,hj⟩ := hm' (c i) (hc i)
  linarith [pairs j i]

def FiniteCore : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane} {ρ : ℝ},
    Minimum P c R o ρ → Pierces (fun i => geoDisk P (c i) (R i)) P 4

theorem exact_iff_core : ExactFour ↔ FiniteCore := by
  rw [exact_iff_upper]
  constructor
  · intro h ι _ P c R o ρ m
    have hr (i : ι) := m.positive.le.trans (m.radii i)
    exact h P m.region ι c R m.centers hr fun i j =>
      (pair_criterion m.region (m.centers i) (m.centers j) (hr i) (hr j)).mpr (m.pairs i j)
  · intro h
    apply reduce_to_finite 4 (fun _ hp c _ _ hr => (compact_disk hp.1 c hr).isClosed)
    intro P hp ι _ c R hc hr hm
    by_cases hn : ∃ p ∈ P, ∀ i, p ∈ geoDisk P (c i) (R i)
    · obtain ⟨p,hp',hh⟩ := hn
      exact ⟨fun _ => p,fun _ => hp',fun i => ⟨0,hh i⟩⟩
    obtain ⟨o,ρ,m⟩ := minimize hp c R hc hr hm hn
    exact h m

#print axioms pair_criterion
#print axioms minimize
#print axioms exact_iff_core
end Piercing

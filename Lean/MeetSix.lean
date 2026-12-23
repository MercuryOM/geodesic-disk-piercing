import Six
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Notch

def sites : I → ℤ × ℤ :=
  ![(108,137),(108,-137),(-365,0),(330,0),(10000,3050),(10000,-3050)]
def fits (i j : I) : Prop :=
  ((coord i).1-(sites j).1)^2+((coord i).2-(sites j).2)^2 ≤ (rad i)^2

instance (i j : I) : Decidable (fits i j) := by unfold fits;infer_instance

theorem inside_site (j : I) : Both (xy (sites j)) := by
  fin_cases j <;> norm_num [Both,xy,sites,pt]

theorem hit {i j : I} (h : fits i j) : xy (sites j) ∈ geoDisk P (C i) (R i) := by
  have hr : 0 ≤ R i := by linarith only [(data i).2.1]
  apply (disk_iff region (centers i) hr).mpr
  refine ⟨(inside_site j).mem,?_⟩
  rw [((inside_site j).see (centers i)).symm.eq_dist]
  apply le_of_sq_le_sq _ hr
  rw [dist_sq]
  change ((↑(coord i).1:ℝ)-(sites j).1)^2+((↑(coord i).2:ℝ)-(sites j).2)^2 ≤ (↑(rad i):ℝ)^2
  exact_mod_cast h

theorem meet : meetAll (fun i => geoDisk P (C i) (R i)) := by
  have all : ∀ i j : I, ∃ l : I, fits i l ∧ fits j l := by decide +kernel
  intro i j
  obtain ⟨l,a,b⟩ := all i j
  exact ⟨_,hit a,hit b⟩

theorem two : Pierces (fun i => geoDisk P (C i) (R i)) P 2 := by
  have all : ∀ i : I, fits i 0 ∨ fits i 1 := by decide +kernel
  refine ⟨![xy (sites 0),xy (sites 1)],?_,?_⟩
  · intro j
    fin_cases j
    · exact (inside_site 0).mem
    exact (inside_site 1).mem
  intro i
  rcases all i with h|h
  · exact ⟨0,hit h⟩
  exact ⟨1,hit h⟩

def U : I → Plane :=
  ![pt (-7/25) (24/25),pt (-7/25) (-24/25),pt 1 0,
    pt (57/185) (176/185),pt (57/185) (-176/185),pt 1 0]

theorem unit (i : I) : ‖U i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [← real_inner_self_eq_norm_sq,dot_xy]
  fin_cases i <;> norm_num [U,pt]

variable {F : Plane → Plane}
theorem image (h : Radial P 0 F) (i : I) : F (C i) = d P 0 (C i) • U i := by
  rw [h.direct (centers i) (origin.see (centers i)),length,sub_zero]
  apply PiLp.ext
  intro j
  rw [PiLp.smul_apply,smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num [U,C,xy,coord,L,len,pt]

theorem minimal (h : Radial P 0 F) (p : Plane) (hp : p ∈ P) :
    ∃ i, 100 ≤ d P (C i) p-R i := by
  have choice : ∃ i : I, L i-R i = 100 ∧ ⟪U i,F p⟫ ≤ 0 := by
    rcases le_total (F p 0) 0 with a|a
    · exact ⟨2,by norm_num [L,R,len,rad],by rw [dot_xy];norm_num [U,pt];exact a⟩
    rcases le_total (F p 1) 0 with b|b
    · exact ⟨0,by norm_num [L,R,len,rad],by rw [dot_xy];norm_num [U,pt];linarith⟩
    exact ⟨1,by norm_num [L,R,len,rad],by rw [dot_xy];norm_num [U,pt];linarith⟩
  obtain ⟨i,hi,he⟩ := choice
  have pr := h.project region origin.mem (centers i) hp (unit i) (image h i)
  rw [length] at pr
  exact ⟨i,by linarith only [pr,hi,he]⟩

theorem minimum : Minimum P C R 0 100 := by
  obtain ⟨F,h,_⟩ := radial_map region origin.mem
  refine ⟨region,centers,origin.mem,by norm_num,fun i => (data i).2.1,?_,?_,minimal h⟩
  · intro i j
    have hr (l : I) : 0 ≤ R l := by linarith only [(data l).2.1]
    exact (pair_criterion region (centers i) (centers j) (hr i) (hr j)).mp (meet i j)
  intro i
  rw [d_symm,length]
  exact (data i).2.2.1

#print axioms meet
#print axioms two
#print axioms minimum
end Piercing.Notch

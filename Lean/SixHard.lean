import MeetSix
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Notch
open Grid
variable {F : Plane → Plane}

theorem support (h : Radial P 0 F) :
    Supported P C R 0 100 365 F (U 0) (U 1) (U 2) := by
  refine ⟨minimum,h,clearance,⟨0,?_,unit _,image h _⟩,⟨1,?_,unit _,image h _⟩,
    ⟨2,?_,unit _,image h _⟩,?_⟩
  · rw [length];norm_num [L,R,len,rad]
  · rw [length];norm_num [L,R,len,rad]
  · rw [length];norm_num [L,R,len,rad]
  norm_num [Surround,det2,U,pt]

theorem gap_value : gapK (U 0) (U 1) = 7/25 := by
  unfold gapK
  rw [div_eq_iff (by norm_num : (2:ℝ) ≠ 0)]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [norm_add_sq_real,unit,unit,dot_xy]
  norm_num [U,pt]

theorem in_gap (i : I) (hi : i=3 ∨ i=4 ∨ i=5) : InFan (U 0) (U 1) (-(U i)) := by
  rw [fan_iff (show 0 < det2 (U 0) (U 1) by norm_num [det2,U,pt]),dnegR,dnegL]
  rcases hi with rfl|rfl|rfl <;> norm_num [det2,U,pt]

theorem failed (h : Radial P 0 F) : ¬ GapPoint P C R 0 F (U 0) (U 1) := by
  rintro ⟨p,hp,H⟩
  have hit (i : I) (hi : i=3 ∨ i=4 ∨ i=5) : d P (C i) p ≤ R i := by
    have a : 0 < d P 0 (C i)-R i := by rw [length];exact (data i).2.2.2.1
    have hr : 0 ≤ R i := by linarith only [(data i).2.1]
    exact ((disk_iff region (centers i) hr).mp (H i _ a (unit i) (image h i) (in_gap i hi))).2
  have lower (i : I) (hi : i=3 ∨ i=4 ∨ i=5) :
      L i-R i ≤ U i 0*F p 0+U i 1*F p 1 := by
    have a := h.project region origin.mem (centers i) hp (unit i) (image h i)
    rw [length,dot_xy] at a
    linarith only [a,hit i hi]
  have upper : ⟪U 5,F p⟫-⟪U 5,F (C 5)⟫ ≤ R 5 := by
    have z := radial_sub h region origin.mem hp (centers 5) (unit 5).le
    rw [d_symm] at z
    exact z.trans (hit 5 (.inr (.inr rfl)))
  rw [image h,length,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,dot_xy] at upper
  have x := lower 3 (.inl rfl)
  have y := lower 4 (.inr (.inl rfl))
  norm_num [U,pt,L,R,len,rad] at upper x y
  linarith only [x,y,upper]

theorem reference (h : Radial P 0 F) : Reference P C R 0 100 F 5 (U 5) := by
  refine ⟨unit _,image h _,?_,?_⟩
  · rw [length];norm_num [L,R,len,rad]
  intro i _
  rw [ratio_eq,ratio_eq]
  apply mul_le_mul_of_nonneg_left _ base_pos.le
  rw [hstar,hstar,length,length]
  have e : (R 5-100)/L 5 = 0.32 := by norm_num [L,R,rad,len]
  rw [e,le_div_iff₀ (data i).1]
  exact (data i).2.2.2.2.1

theorem instance_hard (h : Radial P 0 F) :
    Hard P C R 0 100 365 F (U 0) (U 1) (U 2) 5 (U 5) := by
  have s := support h
  have hk : gapK (U 0) (U 1) < 1/3 := by rw [gap_value];norm_num
  refine ⟨s,reference h,by norm_num,hk,?_,failed h,s.obstruction (failed h) hk,
    s.bad_disk (failed h) hk⟩
  rw [hstar,length]
  norm_num [L,R,len,rad,InTable]

#print axioms failed
#print axioms instance_hard
end Piercing.Notch

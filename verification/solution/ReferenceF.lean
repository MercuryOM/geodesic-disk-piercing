import AxisF
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w : Plane} {ρ B k : ℝ} {F : Plane → Plane}

/-- Chapter VI, reference for the triangle row. No table, local-candidate
    or lower bound on the global rate is used. -/
theorem reference_F (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) (ek : k = gapK u v)
    (hk : 1/4 ≤ k) (kt : k < 1/3) (bd : ρ/k ≤ B) :
    ∃ i g, target P c r o F u v i ∧ ‖g‖ = 1 ∧ F (c i) = d P o (c i) • g ∧
      d P o (c i) < ρ/k ∧ 0.956 < ⟪g,midRay u v⟫ ∧ |det2 (midRay u v) g| < 0.292 ∧
      Virtual c r F g (2.093*ρ) 0 := by
  have m := s.minimum
  have pos := m.positive
  have kp : 0 < k := by linarith
  have hn := (m.directions s.radial).nonopp _ s.first _ s.second
  let e := midRay u v
  have he : ‖e‖ = 1 := mid_unit hn
  have pt : o+(ρ/k) • e ∈ P := by
    apply s.clearance.inner
    rw [mem_closedBall,dist_comm,ray_dist o e (div_pos pos kp).le,he,mul_one]
    exact bd
  unfold GapPoint at fail
  push Not at fail
  obtain ⟨i,g,hz,hg,dir,fan,miss⟩ := fail _ pt
  have dp := (pos.trans_le (m.radii i)).trans (sub_pos.mp hz)
  have cap := m.bound i
  rw [d_symm] at cap
  obtain ⟨j,hu⟩ := s.first
  obtain ⟨j',hv⟩ := s.second
  obtain ⟨f,G⟩ := hu.target_sweep m s.radial hz hg dir
  obtain ⟨f',G'⟩ := hv.target_sweep m s.radial hz hg dir
  obtain ⟨a,b⟩ := mid_dot hu.2.1 hv.2.1 hn
  have hr := pos.le.trans (m.radii i)
  have cross : ∃ t : ℝ, 0 < t ∧ 1+(d P o (c i)-r i)/ρ ≤ t*(⟪g,e⟫-k) ∧
      (1+k)*t+1 < 1/k := by
    rcases midpoint_choice hu.2.1 hv.2.1 hg s.surrounds.1 G.not_antipodal G'.not_antipodal fan
      with h|h
    · exact axis_cross G pos hr cap hu.1 h.1 he h.2 (a.trans ek.symm) kp s.clearance.inner bd miss
    exact axis_cross G' pos hr cap hv.1 h.1 he h.2 (b.trans ek.symm) kp s.clearance.inner bd miss
  obtain ⟨t,ht,lo,hi⟩ := cross
  have test := axis_test m.region m.origin (m.centers i) (m.radii i) s.radial s.clearance.inner
    pos kp kt bd he hg dir (sub_pos.mp hz) cap miss rfl
  have proj : 1+(d P o (c i)-r i)/ρ ≤
      d P o (c i)/ρ*(1-k*⟪g,e⟫-Real.sqrt (1-k^2)*|det2 e g|) := by
    have h1 := m.support_bound s.radial hu.2.1 hu.2.2 hu.1 i
    have h2 := m.support_bound s.radial hv.2.1 hv.2.2 hv.1 i
    rw [dir,real_inner_smul_right] at h1 h2
    have q := axis_projection hu.2.1 hv.2.1 hg (e:=e) hn rfl ek
    field_simp
    rcases le_total ⟪u,g⟫ ⟪v,g⟫ with h|h
    · rw [min_eq_left h] at q
      linarith only [h1,congrArg (fun a => d P o (c i)*a) q]
    rw [min_eq_right h] at q
    linarith only [h2,congrArg (fun a => d P o (c i)*a) q]
  have uc : ⟪g,e⟫^2 + |det2 e g|^2 = 1 := by
    rw [sq_abs,add_comm];exact unit_lagrange hg he
  obtain ⟨dl,ul,yl,ratio⟩ := narrow_F hk kt (div_pos dp pos) (div_pos hz pos)
    ht lo hi test rfl (abs_nonneg _) uc proj
  refine ⟨i,g,⟨sub_pos.mp hz,g,hg,dir,fan⟩,hg,dir,?_,ul,yl,?_⟩
  · field_simp at dl ⊢
    linarith only [dl]
  apply m.virtual_scaled s.radial hg dir rfl hz.le
  have eq : d P o (c i)/ρ/(1+(d P o (c i)-r i)/ρ) =
      d P o (c i)/(ρ+(d P o (c i)-r i)) := by field_simp
  rw [eq] at ratio
  have le := mul_lt_mul_of_pos_left ratio pos
  rw [← mul_div_assoc,mul_comm ρ (2.093:ℝ)] at le
  exact le.le

#print axioms reference_F
end Piercing.Simplified

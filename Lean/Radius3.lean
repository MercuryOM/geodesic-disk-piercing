import SupportPlane
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {i j : ι} {u v w U V W : Plane}

theorem Supported.negative (s : Supported P c R o ρ B F U V W)
    {n : Plane} (hn : n ≠ 0) : ∃ w ∈ activeSet P c R o ρ F, ⟪n,w⟫ < 0 := by
  rcases s.surrounds.negative hn with h|h|h
  · exact ⟨U,s.first,h⟩
  · exact ⟨V,s.second,h⟩
  · exact ⟨W,s.third,h⟩

theorem Supported.projected (s : Supported P c R o ρ B F U V W)
    (hw : w ∈ activeSet P c R o ρ F) (hi : F (c i) = d P o (c i) • u) :
    ρ - d P o (c i) * ⟪u,w⟫ ≤ R i := by
  obtain ⟨k,hk⟩ := hw
  have h := s.minimum.support_bound s.radial hk.2.1 hk.2.2 hk.1 i
  rwa [hi,real_inner_smul_right,real_inner_comm u w] at h

theorem Supported.cap_witness (s : Supported P c R o ρ B F U V W)
    {H S T : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hj : F (c j) = d P o (c j) • v) (hd : 0 < d P o (c j))
    (hH : 0 ≤ H) (hS : 0 < S) (hT : 0 < T) (hs : S^2 = 1-⟪u,v⟫^2) (ht : T^2 = 1-H^2)
    (hr : R j - ρ ≤ H * d P o (c j)) :
    ∃ w ∈ activeSet P c R o ρ F, ⟪u,w⟫ ≤ |⟪u,v⟫| * H - S*T := by
  let n := (S*T) • v + H • (u-⟪u,v⟫ • v)
  have hne : n ≠ 0 := by
    have h : ⟪n,v⟫ = S*T := by
      unfold n
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,
        inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
      ring
    intro e
    rw [e,inner_zero_left] at h
    exact (mul_pos hS hT).ne h
  obtain ⟨w,hw,he⟩ := s.negative hne
  have hw1 := (s.minimum.directions s.radial).units w hw
  have hx : -H ≤ ⟪v,w⟫ := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [s.projected hw hj,hr]
  unfold n at he
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at he
  have sq := perpendicular_sq hu hv hw1
  rw [← hs] at sq
  obtain ⟨hx',hy⟩ := cap_scalar hH hS hT ht sq hx he
  rw [inner_sub_left,real_inner_smul_left] at hy
  have he' : ⟪u,v⟫ * ⟪v,w⟫ ≤ |⟪u,v⟫| * H := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx' (abs_nonneg _)
  exact ⟨w,hw,by linarith only [hy,he']⟩

/-- Section 3, formula (3), before normalizing the minimum radius to one. -/
theorem Supported.radius3 (s : Supported P c R o ρ B F U V W) {H : ℝ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hi : F (c i) = d P o (c i) • u) (hj : F (c j) = d P o (c j) • v)
    (hd : 0 < d P o (c j)) (hH : 0 ≤ H) (h1 : H < 1)
    (hr : R j - ρ ≤ H * d P o (c j)) :
    ρ + d P o (c i) * max 0 (Real.sqrt (1-⟪u,v⟫^2) * Real.sqrt (1-H^2) - |⟪u,v⟫| * H) ≤ R i := by
  let S := Real.sqrt (1-⟪u,v⟫^2)
  let T := Real.sqrt (1-H^2)
  have ht : 0 < 1-H^2 := by nlinarith
  have hs : 0 ≤ 1-⟪u,v⟫^2 := by nlinarith [unit_lagrange hu hv,sq_nonneg (det2 v u)]
  rcases le_total (S*T - |⟪u,v⟫| * H) 0 with h|h
  · rw [max_eq_left h,mul_zero,add_zero]
    exact s.minimum.radii i
  rw [max_eq_right h]
  rcases (Real.sqrt_nonneg (1-⟪u,v⟫^2)).eq_or_lt with hz|hz
  · have h0 : S = 0 := hz.symm
    change ρ + _ * (S*T - _) ≤ _
    rw [h0,zero_mul]
    linarith only [s.minimum.radii i,mul_nonneg (d_nonneg P o (c i)) (mul_nonneg (abs_nonneg ⟪u,v⟫) hH)]
  obtain ⟨w,hw,he⟩ := s.cap_witness hu hv hj hd hH hz (Real.sqrt_pos.mpr ht)
    (Real.sq_sqrt hs) (Real.sq_sqrt ht.le) hr
  linarith only [s.projected hw hi,mul_le_mul_of_nonneg_left he (d_nonneg P o (c i))]

#print axioms Supported.cap_witness
#print axioms Supported.radius3
end Piercing


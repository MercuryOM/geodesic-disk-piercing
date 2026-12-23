import Contacts
open Set Filter
open scoped Topology RealInnerProductSpace
namespace Piercing
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {i : ι} {u v w n : Plane}

private theorem small_norm (hB : 0 < B) (n : Plane) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ‖a • n‖ < B := by
  have hc : ContinuousAt (fun a : ℝ => ‖a • n‖) 0 := by fun_prop
  exact (hc.eventually (gt_mem_nhds (by simpa using hB))).filter_mono nhdsWithin_le_nhds

private theorem toward {b : ℝ} (hb : 0 < b) (hw : ‖w‖ = 1) (h : 0 < ⟪n,w⟫) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), dist (o+b • w) (o+a • n) < b := by
  have hc : ContinuousAt (fun a : ℝ => a*‖n‖^2) 0 := by fun_prop
  have ev : ∀ᶠ a in 𝓝[>] (0:ℝ), a*‖n‖^2 < 2*b*⟪n,w⟫ :=
    (hc.eventually (gt_mem_nhds (by dsimp;rw [zero_mul]; positivity))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,ev] with a ha he
  change 0 < a at ha
  rw [dist_add_left,dist_comm,dist_eq_norm]
  have hsq : ‖a • n - b • w‖^2 < b^2 := by
    rw [norm_sub_sq_real,norm_smul,norm_smul,hw,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos ha,abs_of_pos hb,real_inner_smul_left,real_inner_smul_right]
    linarith only [mul_lt_mul_of_pos_left he ha]
  nlinarith

theorem Contact.decrease (hi : Contact P c R o ρ F i w) (m : Minimum P c R o ρ)
    (hF : Radial P o F) (hB : 0 < B) (hf : Filled P o u v B)
    (hw : InFan u v w) (hn : InFan u v n) (h : 0 < ⟪n,w⟫) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), d P (c i) (o+a • n) - R i < ρ := by
  obtain ⟨k,hk,h'⟩ := hi.prefix m hF
  let b := min k B
  have hb : 0 < b := lt_min hk hB
  obtain ⟨hm,heq⟩ := h' b hb.le (min_le_left _ _)
  have hbw : ‖b • w‖ ≤ B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hb,hi.2.1,mul_one]
    exact min_le_right _ _
  filter_upwards [self_mem_nhdsWithin,small_norm hB n,toward (o := o) hb hi.2.1 h] with a ha hsmall hdist
  have han := hn.smul (show 0 ≤ a from le_of_lt ha)
  have hq := hf _ han hsmall.le
  have vis := hf.see (hw.smul hb.le) han hbw hsmall.le
  have e := d_triangle m.region (m.centers i) hm hq
  rw [vis.eq_dist] at e
  linarith only [hi.1,heq,e,hdist]

theorem Minimum.three [Finite ι] (m : Minimum P c R o ρ) (hF : Radial P o F) :
    Triple (activeSet P c R o ρ F) := by
  by_contra hn
  obtain ⟨j,z,hj,hz,ej,_⟩ := m.active hF
  have D := m.directions hF
  obtain ⟨u,hu,v,hv,hd,hall⟩ := Directions.fan (m.finite_active F) D
    ⟨z,j,hj,hz,ej⟩ hn
  obtain ⟨B,hB,hf⟩ := m.small_fan hF hu hv hd
  let n := u+v
  have hs : InFan u v n := ⟨1,1,zero_le_one,zero_le_one,by simp [n]⟩
  have mem : ∀ᶠ a in 𝓝[>] (0:ℝ), o+a • n ∈ P := by
    filter_upwards [self_mem_nhdsWithin,small_norm hB n] with a ha hb
    exact hf _ (hs.smul (le_of_lt ha)) hb.le
  have all : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, d P (c i) (o+a • n) - R i < ρ := by
    rw [eventually_all]
    intro i
    have e := m.bound i
    rcases e.eq_or_lt with eq|lt
    · rw [d_symm] at eq
      obtain ⟨w,hw,he⟩ := m.direction hF (m.positive.trans_eq eq.symm)
      have hi : Contact P c R o ρ F i w := ⟨eq,hw,he⟩
      have fw := hall w ⟨i,hi⟩
      have hne : w ≠ 0 := by intro h; simp [h] at hw
      exact hi.decrease m hF hB hf fw hs
        (fan_positive (D.units _ hu) (D.units _ hv) (D.nonopp _ hu _ hv) fw hne)
    · have hc : Tendsto (fun a : ℝ => o+a • n) (𝓝[>] 0) (𝓝 o) := by
        have hcont : Continuous (fun a : ℝ => o+a • n) := by fun_prop
        simpa using hcont.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
      have ht := (continuous_distance m.region (m.centers i) o m.origin).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hc,mem⟩)
      exact (ht.sub_const (R i)).eventually (gt_mem_nhds lt)
  obtain ⟨a,ha,ha'⟩ := (mem.and all).exists
  obtain ⟨i,hi⟩ := m.minimal _ ha
  exact hi.not_gt (ha' i)

#print axioms Contact.decrease
#print axioms Minimum.three
end Piercing

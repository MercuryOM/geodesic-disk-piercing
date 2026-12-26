import Fan
open Set Filter NormedSpace
open scoped Topology
namespace Piercing

variable {V : Set Plane} {o x v : Plane}

theorem det_smul_l (v x : Plane) (a : ℝ) : det2 (a • v) x = a * det2 v x := by
  simp only [det2,PiLp.smul_apply,smul_eq_mul]; ring

private theorem edge_avoid {y : Plane} (hy : y ≠ 0) (hv : ‖v‖ = 1)
    (h : det2 x v ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), axis y (x+a • v) ≠ 0 := by
  by_cases e : axis y x = 0
  · have h' : axis y v ≠ 0 := by
      intro hn
      change det2 y v = 0 at hn
      obtain ⟨b,hb⟩ := parallel_of_zero hv (show det2 v y = 0 by rw [det_flip,hn,neg_zero])
      have hb' : b ≠ 0 := by intro h0; rw [h0,zero_smul] at hb; contradiction
      change det2 y x = 0 at e
      rw [hb,det_smul_l,det_flip v x] at e
      exact mul_ne_zero hb' (neg_ne_zero.mpr h) e
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [map_add,e,zero_add,map_smul,smul_eq_mul]
    exact mul_ne_zero (ne_of_gt ha) h'
  have hc : Continuous (fun a : ℝ => axis y (x + a • v)) :=
    (axis y).continuous_of_finiteDimensional.comp (by fun_prop)
  exact (hc.continuousAt.eventually_ne (x := (0:ℝ)) (by simpa using e)).filter_mono nhdsWithin_le_nhds

theorem perturb_ordinary (hV : V.Finite) (o : Plane) (hv : ‖v‖ = 1) (h : det2 x v ≠ 0) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), Ordinary V o (normalize (x+a • v)) := by
  have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), x+a • v ≠ 0 := by
    have hx : x ≠ 0 := by intro e; simp [e,det2] at h
    have hc : ContinuousAt (fun a : ℝ => x+a • v) 0 := by fun_prop
    exact (hc.eventually_ne (by simpa using hx)).filter_mono nhdsWithin_le_nhds
  unfold Ordinary
  rw [hV.eventually_all]
  intro w _
  by_cases hw : w-o = 0
  · filter_upwards [he] with a ha t ht eq
    have hn := congrArg norm eq
    rw [hw,norm_zero,norm_smul,norm_normalize ha,Real.norm_eq_abs,abs_of_pos ht,mul_one] at hn
    exact ht.ne hn
  filter_upwards [edge_avoid hw hv h] with a ha t _ eq
  apply ha
  change det2 _ _ = 0
  rw [eq,det_smul_l]
  change t * det2 (‖x+a • v‖⁻¹ • (x+a • v)) _ = 0
  rw [det_smul_l,det_same,mul_zero,mul_zero]

theorem perturb_limit (hx : x ≠ 0) (v : Plane) :
    Tendsto (fun a : ℝ => normalize (x+a • v)) (𝓝[>] 0) (𝓝 (normalize x)) := by
  have h : ContinuousAt (fun a : ℝ => ‖x+a • v‖⁻¹ • (x+a • v)) 0 := by
    have hc : ContinuousAt (fun a : ℝ => x+a • v) 0 := by fun_prop
    exact (hc.norm.inv₀ (by simpa using hx)).smul hc
  simpa only [NormedSpace.normalize,zero_smul,add_zero] using h.continuousWithinAt (s := Ioi 0) |>.tendsto

#print axioms perturb_ordinary
end Piercing



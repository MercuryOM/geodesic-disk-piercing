import WallCost
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w x : Plane} {j : ι}

/-- A support on each side of the large filled sector and the direction of
    an actual disk missing the bisector probe. -/
def Wall (P : Set Plane) (o u v : Plane) (ρ : ℝ) :=
  ∃ y, ‖y‖ = 1 ∧ InFan u v (-y) ∧ Surround u v y ∧
    ((1/2 < -⟪y,u⟫ ∧ Filled P o y u (15/4*ρ)) ∨
     (1/2 < -⟪y,v⟫ ∧ Filled P o y v (15/4*ρ)))

theorem wall_case (S : Supported P C R o ρ B F u v w) (failed : ¬ GapPoint P C R o F u v) (hk : gapK u v < 0.13)
    (hB : 2*ρ ≤ (1-gapK u v)*B) : Wall P o u v ρ := by
  have g := S.minimum
  have H := g.directions S.radial
  have hu := H.units _ S.first
  have hv := H.units _ S.second
  have he := mid_unit (H.nonopp _ S.first _ S.second)
  have hd := S.surrounds.1
  have hk0 := (gap_values hu hv hd (by linarith)).1
  have hk1 : gapK u v < 1 := by linarith
  obtain ⟨a,b⟩ := mid_dot hu hv (H.nonopp _ S.first _ S.second)
  let t := 2*ρ/(1-gapK u v)
  have hp := g.positive
  have ht : (1-gapK u v)*t = 2*ρ := mul_div_cancel₀ _ (sub_pos.mpr hk1).ne'
  have ht0 : 0 < t := div_pos (by positivity) (sub_pos.mpr hk1)
  have htB : t ≤ B := (div_le_iff₀ (sub_pos.mpr hk1)).mpr (by rwa [mul_comm B])
  have hm : o+t • midRay u v ∈ P := S.clearance.inner (by
    rw [mem_closedBall,dist_comm,raydist he ht0.le];exact htB)
  have nf : ¬ ∀ i y, 0 < d P o (C i)-R i → ‖y‖ = 1 →
      F (C i) = d P o (C i) • y → InFan u v (-y) →
      o+t • midRay u v ∈ geoDisk P (C i) (R i) :=
    fun h => failed ⟨_,hm,h⟩
  push Not at nf
  obtain ⟨i,y,hz,hy,ey,fy,miss⟩ := nf
  obtain ⟨d,h1⟩ := S.first
  obtain ⟨e,h2⟩ := S.second
  obtain ⟨f,G⟩ := h1.target_sweep g S.radial hz hy ey
  obtain ⟨f',K⟩ := h2.target_sweep g S.radial hz hy ey
  have hyu := strict_fan hu hy hd.ne' fy G.not_antipodal
  have hyv := strict_fan hv hy (by rw [det_flip];exact neg_ne_zero.mpr hd.ne') fy.swap K.not_antipodal
  have q := opposed_fan hd fy
  have hs : Surround u v y := ⟨hd,q.2.lt_of_ne (by rw [det_flip,ne_eq,eq_comm,neg_eq_zero];exact hyv),
    q.1.lt_of_ne hyu.symm⟩
  have hr := hp.le.trans (g.radii i)
  have hi := g.bound i
  rw [d_symm] at hi
  refine ⟨y,hy,fy,hs,?_⟩
  rcases midpoint_choice hu hv hy hd G.not_antipodal K.not_antipodal fy with h|h
  · exact .inl (sector G S.clearance hp hr hz hi h1.1 h.1 h.2 he hk0.le hk1 a ht ht0 htB miss).symm
  exact .inr (sector K S.clearance hp hr hz hi h2.1 h.1 h.2 he hk0.le hk1 b ht ht0 htB miss).symm

#print axioms wall_case
end Piercing.Long

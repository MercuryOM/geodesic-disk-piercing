import OrderSweep
open Set
open scoped RealInnerProductSpace
namespace Piercing

variable {P : Set Plane} {o c p q u e : Plane} {B r t s z : ℝ} {F : Plane → Plane}

theorem radial_map (hp : SimpleRegion P) (ho : o ∈ P) :
    ∃ F, Radial P o F ∧ ∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ d P x y := by
  obtain ⟨F,h⟩ := radial_exists hp ho (unique_at hp ho)
  exact ⟨F,h,fun _ hx _ hy => h.nonexpansive hp ho hx hy⟩

theorem visible_convex (hp : SimpleRegion P) (hc : c ∈ P) (ho : o ∈ P) (hq : q ∈ P)
    (vis : Visible P o q) (ht : t ∈ timeSet) :
    d P c (linePt o q t) ≤ (1-t)*d P c o + t*d P c q :=
  chord_convex hp hc ho hq vis ht (unique_at hp (vis ht))

theorem large_crossing_hit (hp : SimpleRegion P) (hc : c ∈ P) (ho : o ∈ P)
    (hq : q ∈ P) (hvis : Visible P o q)
    (hQ : q-o = t • e) (hP : p-o = s • e)
    (hs : 0 < s) (hst : s ≤ t) (hr : 0 ≤ r)
    (hz : z = d P c o - r) (hb : d P c q ≤ r-z*(t/s-1)) :
    p ∈ geoDisk P c r := by
  have ht := hs.trans_le hst
  have hpm : p ∈ P := by
    rw [ray_point ht hQ hP]
    exact hvis ⟨div_nonneg hs.le ht.le,(div_le_one ht).mpr hst⟩
  exact large_hit hp hc ho hq hvis (unique_at hp hpm) hQ hP hs hst hr hz hb

/-- Every point *before* the cut is required to be interior. The cut itself
    may lie on the boundary. No extrapolation along a mere boundary ray. -/
theorem Radial.truncate (hF : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    (hc : c ∈ P) (hdir : F c = d P o c • u) (hB : 0 < B) (hle : B ≤ d P o c)
    (hi : ∀ a : ℝ, 0 ≤ a → a < B → o + a • u ∈ interior P) :
    o + B • u ∈ P ∧ d P o (o + B • u) = B ∧ B + d P (o + B • u) c = d P o c := by
  have hd := hB.trans_le hle
  have ne : o ≠ c := by
    intro h
    rw [← h,d_self ho] at hd
    exact lt_irrefl _ hd
  obtain ⟨V,hV⟩ := corners_exist hp
  obtain ⟨f,hf⟩ := exists_geodesic hp ho hc
  obtain ⟨a,ha,ha0,vis,stop,_⟩ := hf.first_stop hp hV ne
  let k := d P o (f a)
  have hk : 0 < k := by unfold k; rw [hf.from_start ha]; exact mul_pos ha0 hd
  have step : Step P o c (f a) := by
    refine ⟨hf.inside ha,?_,vis,?_⟩
    · intro h
      unfold k at hk
      rw [h,d_self ho] at hk
      exact lt_irrefl _ hk
    have h := hf.split start_mem ha end_mem ha.1 ha.2
    rwa [hf.start,hf.finish] at h
  have hu : unitDir o (f a) = u := by
    apply smul_right_injective Plane hd.ne'
    exact (hF.along c hc _ step).symm.trans hdir
  have e : f a-o = k • u := by
    unfold k
    rw [← hu,vis.eq_dist,dir_mul step.ne]
  have hb : B ≤ k := by
    rcases stop with he|hm
    · unfold k
      rwa [he,hf.finish]
    by_contra! hn
    have h' := hi k hk.le hn
    rw [← e,add_sub_cancel] at h'
    exact (hV.2.1 hm).2 h'
  have ht : B/k ∈ timeSet := ⟨div_nonneg hB.le hk.le,(div_le_one hk).mpr hb⟩
  obtain ⟨h1,h2⟩ := trim_step hp ho hc step ht
  have eq : linePt o (f a) (B/k) = o+B • u := by
    rw [linePt,e,smul_smul,div_mul_cancel₀ _ hk.ne']
  have h3 : d P o (linePt o (f a) (B/k)) = B := by
    have hseg := line_between o (f a) ht
    have v : Visible P o (linePt o (f a) (B/k)) := visible_iff.mpr
      (((convex_segment o (f a)).segment_subset (left_mem_segment ℝ _ _) hseg.mem_segment).trans
        (visible_iff.mp vis))
    have h' := line_dist o (f a) 0 (B/k)
    rw [line_zero,Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg ht.1,← vis.eq_dist] at h'
    rw [v.eq_dist,h']
    exact div_mul_cancel₀ _ hk.ne'
  unfold way at h2
  rw [h3] at h2
  rw [← eq]
  exact ⟨h1,h3,h2⟩

theorem Radial.far_hit (hF : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    (hc : c ∈ P) (hdir : F c = d P o c • u) (hB : 0 < B) (hle : B ≤ d P o c)
    (hi : ∀ a : ℝ, 0 ≤ a → a < B → o + a • u ∈ interior P)
    (hr : 0 ≤ r) (hvis : Visible P (o+B • u) p)
    (hd : dist (o+B • u) p ≤ B-(d P o c-r)) : p ∈ geoDisk P c r := by
  obtain ⟨hq,_,e⟩ := hF.truncate hp ho hc hdir hB hle hi
  have hpm : p ∈ P := by simpa using hvis end_mem
  apply (disk_iff hp hc hr).mpr
  refine ⟨hpm,?_⟩
  have h := d_triangle hp hc hq hpm
  rw [d_symm P c (o+B • u),hvis.eq_dist] at h
  linarith

theorem Minimum.setup {ι : Type} {C : ι → Plane} {R : ι → ℝ} {ρ : ℝ}
    (m : Minimum P C R o ρ) :
    ∃ F, Radial P o F ∧
      (∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ d P x y) ∧
      (∃ j w, d P o (C j) - R j = ρ ∧ ‖w‖ = 1 ∧ F (C j) = d P o (C j) • w ∧
        ∀ i, ρ - ⟪w,F (C i)⟫ ≤ R i) ∧
      ∀ i j, 0 < d P o (C i) - R i → 0 < d P o (C j) - R j →
        ∃ u v f, Sweep P o (C i) (C j) u v (R i) (R j) F f ∧ u + v ≠ 0 :=
  m.radial_setup (unique_at m.region m.origin)

#print axioms radial_map
#print axioms visible_convex
#print axioms large_crossing_hit
#print axioms Radial.truncate
#print axioms Radial.far_hit
#print axioms Minimum.setup
end Piercing

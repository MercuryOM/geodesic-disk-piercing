import QuadValue
open Set
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o a b u v j e q : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s t l D Z X : ℝ}

/-- A radial obstruction need only bound the visible part of the second ray.
    The putative point at distance Z need not belong to the domain. -/
theorem second (G : Sweep P o a b u v r s F f)
    (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (hj : ‖j‖ = 1) (fan : InFan e v j) (hn : j=e ∨ det2 e v ≠ 0)
    (cut : CutRay P o j Z) (hs : d P o b-s = ρ) (top : Z*⟪e,j⟫ ≤ X) :
    d P a q ≤ r-(ρ+Real.sqrt (Z^2+t^2-2*t*X)-Z) := by
  obtain ⟨p,k,hp,he⟩ := G.after h eq hj fan hn
  have hk := cut k hp.pos (by rw [← hp.ray,add_sub_cancel];exact hp.vis)
  have lo := d_triangle G.region G.base hp.mem G.right
  rw [hp.len,d_symm P p b] at lo
  have h1 : dist (t • e) (k • j) ≤ d P q p := by
    rw [← h.ray,← hp.ray,dist_sub_right]
    exact euclidean_le G.region h.mem hp.mem
  have h2 : dist (k • j) (Z • j) = Z-k := by
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,hj,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hk)]
  have h3 : Real.sqrt (Z^2+t^2-2*t*X) ≤ dist (t • e) (Z • j) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨dist_nonneg,?_⟩
    rw [dist_eq_norm,norm_sub_sq_real,Grid.norm_axis h.unit,Grid.norm_axis hj,
      real_inner_smul_left,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left top h.pos.le]
  linarith only [h3,h1,h2,dist_triangle (t • e) (k • j) (Z • j),lo,hs,eq,he,G.meet]

theorem dual_hit (G : Sweep P o a b u v r s F f) (cl : Clearance P o ρ B)
    (hr : 0 ≤ r) (hz : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hf : InFan u v e)
    (hj : ‖j‖ = 1) (fan : InFan e v j) (hn : j=e ∨ det2 e v ≠ 0)
    (cut : CutRay P o j Z) (top : Z*⟪e,j⟫ ≤ X)
    (hl : 0 < l) (hb : l ≤ B) (guard : Guard P o e v ρ (ρ/l))
    (hpos : 0 < d P o a-r) (hDr : D ≤ r) (hDB : D ≤ B)
    (test : Test ρ l X Z D) : o+l • e ∈ geoDisk P a r := by
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := G.closed_crossing hd he hf
  have hq' : Passage P o q e t := ⟨hq,he,ht,hv,eq⟩
  rcases le_or_gt t l with h|h
  · have bound := second G hq' heq hj fan hn cut hs top
    have h0 : 0 ≤ Z^2+t^2-2*t*X := by
      linarith only [test.2.2.2.1,sq_nonneg (t-X)]
    obtain ⟨hm,ineq⟩ := test.value ht.le h (Real.sqrt_nonneg _) (Real.sq_sqrt h0)
    exact route G.region cl G.base G.left hpos hr hq' h hb hm bound hDr hDB ineq
  apply large_crossing_hit G.region G.left G.base hq hv eq (add_sub_cancel_left o (l • e))
    hl h.le hr (show d P o a-r = d P a o-r by rw [d_symm])
  have h1 := sub_nonneg.mpr ((one_le_div hl).mpr h.le)
  have hh : ρ*(t/l-1) = ρ/l*t-ρ := by ring
  linarith only [hh,mul_le_mul_of_nonneg_right hz h1,G.guard hs hq' heq guard]

#print axioms dual_hit
end Piercing.Long

import QuadRoute
open Set
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o a b x y e : Plane} {F : Plane → Plane} {f : ℝ → Plane}
    {t ρ B c D r s : ℝ}

theorem linear_test (_hp : 0 < ρ) (hc : 0 < c) (hc1 : c ≤ 1) (hB : B*c = ρ)
    (_ht : 0 ≤ t) (hle : t ≤ B) (hd : B ≤ 2*c*D) :
    t*(B-t) ≤ (ρ-c*t)*(2*D-(ρ-c*t)) := by
  have h1 := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hle)
  have h2 : 0 ≤ 1-c^2 := by nlinarith only [hc,hc1]
  rw [← hB]
  linarith only [h1,mul_nonneg h2 (sq_nonneg (B-t))]

theorem guarded (G : Sweep P o a b x y r s F f) (cl : Clearance P o ρ B)
    (hp : 0 < ρ) (hr : ρ ≤ r) (hz : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 x y ≠ 0) (he : ‖e‖ = 1) (hf : InFan x y e)
    (hc : 0 < c) (hc1 : c ≤ 1) (hB : B*c = ρ) (hy : -c ≤ -⟪y,e⟫)
    (guard : Guard P o e y ρ c) (hpos : 0 < d P o a-r)
    (hD : B ≤ 2*c*D) (hDr : D ≤ r) (hDB : D ≤ B) : o+B • e ∈ geoDisk P a r := by
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := G.closed_crossing hd he hf
  have hq' : Passage P o q e t := ⟨hq,he,ht,hv,eq⟩
  have hB0 := hp.trans cl.strict
  rcases le_or_gt t B with h|h
  · have h2 := G.radial.project G.region G.base G.right hq G.unitV G.dirV
    rw [hq'.image G.radial,real_inner_smul_right] at h2
    have hm : 0 ≤ ρ-c*t := by linarith only [mul_le_mul_of_nonneg_left h hc.le,hB]
    have hb : d P a q ≤ r-(ρ-c*t) := by
      linarith only [heq,G.meet,h2,hs,mul_le_mul_of_nonneg_right hy ht.le]
    exact route G.region cl G.base G.left hpos (hp.le.trans hr) hq' h le_rfl hm hb
      hDr hDB (linear_test hp hc hc1 hB ht.le h hD)
  apply large_crossing_hit G.region G.left G.base hq hv eq (add_sub_cancel_left o (B • e))
    hB0 h.le (hp.le.trans hr) (show d P o a-r = d P a o-r by rw [d_symm])
  have h1 := sub_nonneg.mpr ((one_le_div hB0).mpr h.le)
  have hh : ρ*(t/B-1) = c*t-ρ := by rw [← hB];field_simp
  linarith only [hh,mul_le_mul_of_nonneg_right hz h1,G.guard hs hq' heq guard]

#print axioms guarded
end Piercing.Long


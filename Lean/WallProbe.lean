import WallAngle
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o a b u v p n e : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {r s B ρ t k : ℝ}

theorem raydist (he : ‖e‖ = 1) (ht : 0 ≤ t) : dist o (o+t • e) = t := by
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,he,mul_one]

theorem miss_dir (hp : SimpleRegion P) (hp' : p ∈ P) (ha : a ∈ P)
    (hr : 0 ≤ r) (miss : p ∉ geoDisk P a r) :
    ∃ M : Plane → Plane, Radial P p M ∧ ∃ n : Plane,
      ‖n‖ = 1 ∧ M a = d P p a • n ∧ r < d P p a := by
  have h : r < d P p a := by
    rw [d_symm]
    exact lt_of_not_ge fun le => miss ((disk_iff hp ha hr).mpr ⟨hp',le⟩)
  obtain ⟨M,hm,_⟩ := radial_map hp hp'
  have ne : a ≠ p := by
    intro eq
    rw [eq,d_self hp'] at h
    exact h.not_ge hr
  obtain ⟨z,hz⟩ := step_exists hp hp' ha ne
  exact ⟨M,hm,_,norm_unit hz.ne,hm.along _ ha _ hz,h⟩

theorem probe (G : Sweep P o a b u v r s F f)
    (cl : Clearance P o ρ B) (hp : 0 < ρ) (hr : 0 ≤ r)
    (hz : 0 < d P o a-r) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (hf : InFan u v e) (he : ‖e‖ = 1)
    (hk : 0 ≤ k) (hk1 : k < 1) (ev : -⟪v,e⟫ = k)
    (ht : (1-k)*t = 2*ρ) (ht0 : 0 < t) (htB : t ≤ B)
    (mem : o+t • e ∈ P) (rad : Radial P (o+t • e) M)
    (hn : ‖n‖ = 1) (en : M a = d P (o+t • e) a • n) (miss : r < d P (o+t • e) a) :
    k < ⟪n,e⟫ := by
  obtain ⟨q,hq,l,hl,hv,eq,es⟩ := G.closed_crossing hd he hf
  have h1 := G.radial.project G.region G.base G.left hq G.unitU G.dirU
  have h2 := G.radial.project G.region G.base G.right hq G.unitV G.dirV
  rw [G.radial.direct hq hv,eq,real_inner_smul_right] at h1 h2
  have hb : d P a q ≤ r-ρ-k*l := by rw [← ev];linarith only [es,G.meet,h2,hs]
  have hlt : t < l := by
    by_contra! le
    have vis := see cl (show dist o o ≤ B by rw [dist_self];linarith)
      ((raydist (o := o) he ht0.le).trans_le htB)
    have hmiss : o+t • e ∉ geoDisk P a r := by
      intro h
      have hh := ((disk_iff G.region G.left hr).mp h).2
      rw [d_symm] at hh
      exact miss.not_ge hh
    have sm := small_miss G.region G.left vis he eq (add_sub_cancel_left o (t • e))
      hl.le le hr hb hmiss
    have hu := real_inner_le_norm u e
    rw [G.unitU,he,mul_one] at hu
    have lh : ρ ≤ (1-k)*l := by
      linarith only [h1,hb,hz,mul_le_mul_of_nonneg_left hu hl.le]
    linarith only [mul_lt_mul_of_pos_left sm (sub_pos.mpr hk1),ht,
      mul_le_mul_of_nonneg_left lh (show 0 ≤ 1+k by linarith)]
  have hv' : Visible P (o+t • e) q := by
    have w := (line_between o q (show t/l ∈ timeSet from
      ⟨div_nonneg ht0.le hl.le,(div_le_one hl).mpr hlt.le⟩)).mem_segment
    rw [linePt,eq,smul_smul,div_mul_cancel₀ _ hl.ne'] at w
    exact visible_iff.mpr (((convex_segment o q).segment_subset w
      (right_mem_segment ℝ o q)).trans (visible_iff.mp hv))
  have pa := rad.project G.region mem G.left hq hn en
  rw [rad.direct hq hv',← sub_sub,eq,← sub_smul,real_inner_smul_right] at pa
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hlt.le)
  linarith only [miss,hb,pa,hp,mul_nonneg hk ht0.le]

#print axioms probe
end Piercing.Long

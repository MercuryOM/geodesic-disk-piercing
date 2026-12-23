import LimitRay
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o c b u v e q : Plane} {F : Plane → Plane}
    {f : ℝ → Plane} {r s a ρ t : ℝ}

theorem Sweep.closed_crossing (H : Sweep P o c b u v r s F f)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hfan : InFan u v e) :
    ∃ q ∈ P, ∃ t : ℝ, 0 < t ∧ Visible P o q ∧ q-o = t • e ∧
      d P c q + d P b q = d P c b := by
  rcases hd.lt_or_gt with h|h
  · obtain ⟨g,hg⟩ := exists_geodesic H.region H.right H.left
    have G : Sweep P o b c v u s r F g :=
      ⟨H.region,H.base,H.right,H.left,H.radial,hg,H.unitV,H.unitU,H.dirV,H.dirU,
        by rw [d_symm,add_comm];exact H.meet,by rw [add_comm];exact H.positive⟩
    obtain ⟨j,hj,k,hk,vis,eq⟩ := G.limit_ray (by rw [det_flip];linarith) he
      ((InFan.right v u).nest (InFan.left v u) hfan)
    have h' := hg.split start_mem hj end_mem hj.1 hj.2
    rw [hg.start,hg.finish,d_symm P (g j) c,d_symm P b c,add_comm] at h'
    exact ⟨g j,hg.inside hj,k,hk,vis,eq,h'⟩
  obtain ⟨j,hj,k,hk,vis,eq⟩ := H.limit_ray h he hfan
  have h' := H.path.split start_mem hj end_mem hj.1 hj.2
  rw [H.path.start,H.path.finish,d_symm P (f j) b] at h'
  exact ⟨f j,H.path.inside hj,k,hk,vis,eq,h'⟩

structure Clip (P : Set Plane) (o e : Plane) (s a : ℝ) : Prop where
  pos : 0 ≤ a
  bound : a ≤ s
  visible : Visible P o (o+a • e)
  maximal : ∀ t : ℝ, 0 ≤ t → t ≤ s → Visible P o (o+t • e) → t ≤ a

theorem clip_exists (hp : SimpleRegion P) (ho : o ∈ P) (e : Plane) (hs : 0 ≤ s) :
    ∃ a, Clip P o e s a := by
  let T := {a ∈ Icc (0:ℝ) s | Visible P o (o+a • e)}
  have hcl : IsClosed {a : ℝ | Visible P o (o+a • e)} := by
    have eq : {a : ℝ | Visible P o (o+a • e)} =
        ⋂ t ∈ timeSet, (fun a : ℝ => linePt o (o+a • e) t) ⁻¹' P := by
      ext a
      simp only [mem_ofPred_eq,mem_iInter,mem_preimage]
      exact ⟨fun h t ht => h ht,fun h _ ht => h _ ht⟩
    rw [eq]
    exact isClosed_iInter fun t => isClosed_iInter fun _ =>
      hp.1.isClosed.preimage (by unfold linePt;fun_prop)
  have hc : IsCompact T := isCompact_Icc.inter_right hcl
  have h0 : (0:ℝ) ∈ T := ⟨⟨le_rfl,hs⟩,fun _ _ => by simpa [linePt] using ho⟩
  obtain ⟨a,⟨⟨ha,hb⟩,v⟩,h⟩ := hc.exists_isGreatest ⟨0,h0⟩
  exact ⟨a,ha,hb,v,fun _ l u w => h ⟨⟨l,u⟩,w⟩⟩

theorem Clip.before (h : Clip P o e s a) (ht : 0 < t) (hv : Visible P o q)
    (eq : q-o = t • e) : min s t ≤ a := by
  have m := min_le_right s t
  have h0 := le_min (h.pos.trans h.bound) ht.le
  apply h.maximal _ h0 (min_le_left _ _)
  rw [ray_point ht eq (show (o+(min s t) • e)-o = _ from add_sub_cancel_left _ _)]
  have he := line_between o q (show min s t/t ∈ timeSet from
    ⟨div_nonneg h0 ht.le,(div_le_one ht).mpr m⟩)
  exact visible_iff.mpr (((convex_segment o q).segment_subset (left_mem_segment ℝ _ _)
    he.mem_segment).trans (visible_iff.mp hv))

/-- The midpoint test at length 3ρ. Works also at equality and after clipping. -/
theorem Sweep.mid_hit (H : Sweep P o c b u v r s F f)
    (hρ : 0 < ρ) (hr : 0 ≤ r) (hz : d P o c - r ≤ ρ) (hs : d P o b - s = ρ)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hfan : InFan u v e)
    (hk : 1/3 ≤ -⟪v,e⟫) (clip : Clip P o e (3*ρ) a) (hp : 0 < d P o c - r) :
    o+a • e ∈ geoDisk P c r := by
  obtain ⟨q,hq,t,ht,hvis,eq,distEq⟩ := H.closed_crossing hd he hfan
  have h1 := H.radial.project H.region H.base H.left hq H.unitU H.dirU
  have h2 := H.radial.project H.region H.base H.right hq H.unitV H.dirV
  rw [H.radial.direct hq hvis,eq,real_inner_smul_right] at h1 h2
  have hb : d P c q ≤ r-ρ-(-⟪v,e⟫)*t := by linarith only [H.meet,h2,hs,distEq]
  have ep := add_sub_cancel_left o (a • e)
  rcases le_or_gt t a with h|h
  · by_contra miss
    have h3 := small_miss H.region H.left clip.visible he eq ep ht.le h hr hb miss
    have hu := real_inner_le_norm u e
    rw [H.unitU,he,mul_one] at hu
    linarith only [h1,hb,hp,h3,clip.bound,mul_le_mul_of_nonneg_left hu ht.le,
      mul_le_mul_of_nonneg_right hk ht.le,hρ]
  have hclip := (min_le_iff.mp (clip.before ht hvis eq)).resolve_right h.not_ge
  have ha : 0 < a := by linarith
  apply large_crossing_hit H.region H.left H.base hq hvis eq ep ha h.le hr
    (show d P o c - r = d P c o - r by rw [d_symm])
  have h3 := large_crossing (d P o c - r) ρ a t (-⟪v,e⟫)
    ha ht.le hz (by nlinarith) hp.le
  linarith only [hb,h3]

#print axioms Sweep.closed_crossing
#print axioms Sweep.mid_hit
end Piercing

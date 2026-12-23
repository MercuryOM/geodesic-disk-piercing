import WallProbe
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o a b u v n e : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {r s B ρ t k : ℝ}

theorem cost (G : Sweep P o a b u v r s F f)
    (cl : Clearance P o ρ B) (hp : 0 < ρ) (hr : 0 ≤ r)
    (hz : d P o a-r ≤ ρ) (ht : 2*ρ ≤ t) (htB : t ≤ B)
    (he : ‖e‖ = 1) (mem : o+t • e ∈ P) (rad : Radial P (o+t • e) M)
    (hn : ‖n‖ = 1) (en : M a = d P (o+t • e) a • n) (miss : r < d P (o+t • e) a)
    (ph : 0 < ⟪n,e⟫) :
    ⟪n,e⟫ ≤ 1/2 ∧ 1/2+⟪n,e⟫ < ⟪u,n⟫ := by
  have pos : 0 < 2*ρ := by positivity
  have b0 := pos.le.trans (ht.trans htB)
  have pt := (raydist (o := o) he (pos.trans_le ht).le).trans_le htB
  have oo : dist o o ≤ B := by rw [dist_self];exact b0
  have low : 2*ρ ≤ d P o a := by
    by_contra! h
    have dista := (euclidean_le G.region G.base G.left).trans (h.le.trans (ht.trans htB))
    have v1 := G.radial.direct G.left (see cl oo dista)
    have v2 := rad.direct G.left (see cl pt dista)
    rw [en,← sub_sub,← v1,G.dirU] at v2
    have h1 := congrArg (fun q => ⟪q,e⟫) v2
    change ⟪d P (o+t • e) a • n,e⟫ = ⟪d P o a • u - t • e,e⟫ at h1
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,he] at h1
    have hu := real_inner_le_norm u e
    rw [G.unitU,he,mul_one] at hu
    linarith only [h1,mul_le_mul_of_nonneg_left hu (d_nonneg P o a),ht,h,
      mul_pos (hr.trans_lt miss) ph]
  have inr : ∀ b : ℝ, 0 ≤ b → b < 2*ρ → o + b • u ∈ interior P := by
    intro l hl h
    apply cl.open_ball
    rw [mem_ball,dist_comm,raydist G.unitU hl]
    exact h.trans_le (ht.trans htB)
  obtain ⟨ha,_,h2⟩ := G.radial.truncate G.region G.base G.left G.dirU pos low inr
  have vis := see cl pt ((raydist (o := o) G.unitU pos.le).trans_le (ht.trans htB))
  have pr := rad.project G.region mem G.left ha hn en
  rw [rad.direct ha vis,add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm u n,d_symm P a] at pr
  have pr0 := rad.project G.region mem G.left G.base hn en
  rw [rad.direct G.base (see cl pt oo),← sub_sub,sub_self,zero_sub,inner_neg_right,
    real_inner_smul_right,d_symm P a o] at pr0
  have h' := mul_le_mul_of_nonneg_right ht ph.le
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [pr0,hz,miss,h']
  apply lt_of_mul_lt_mul_left _ hp.le
  linarith only [h2,pr,hz,miss,h']

theorem sector (G : Sweep P o a b u v r s F f)
    (cl : Clearance P o ρ B) (hp : 0 < ρ) (hr : 0 ≤ r)
    (hz : 0 < d P o a-r) (hz' : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (hf : InFan u v e) (he : ‖e‖ = 1)
    (hk : 0 ≤ k) (hk1 : k < 1) (ev : -⟪v,e⟫ = k)
    (ht : (1-k)*t = 2*ρ) (ht0 : 0 < t) (htB : t ≤ B)
    (miss : o+t • e ∉ geoDisk P a r) :
    Filled P o u v (15/4*ρ) ∧ 1/2 < -⟪u,v⟫ := by
  have mem : o+t • e ∈ P := cl.inner (by rw [mem_closedBall,dist_comm,raydist he ht0.le];exact htB)
  obtain ⟨M,rad,n,hn,en,h⟩ := miss_dir G.region mem G.left hr miss
  have h1 := probe G cl hp hr hz hs hd hf he hk hk1 ev ht ht0 htB mem rad hn en h
  have tt : 2*ρ ≤ t := by linarith only [ht,mul_nonneg hk ht0.le]
  obtain ⟨h2,pr⟩ := cost G cl hp hr hz' tt htB he mem rad hn en h (hk.trans_lt h1)
  obtain ⟨nr,dir⟩ := angle G.unitU G.unitV he hn hf hk ev rfl h1 h2 pr
  refine ⟨wall G hd (hf.smul ht0.le) ?_ cl hs mem rad hn en h ?_,dir⟩
  · rwa [norm_smul,Real.norm_eq_abs,abs_of_pos ht0,he,mul_one]
  rw [real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_right nr hp.le,
    mul_le_mul_of_nonneg_right tt (hk.trans h1.le),mul_le_mul_of_nonneg_right h2 hp.le]

#print axioms sector
end Piercing.Long

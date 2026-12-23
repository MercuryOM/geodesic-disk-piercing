import RightLimit
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}

theorem Probe.origin (g : Probe P o a p n M r) (G : Sweep P o a b u v r s F f)
    (cl : Clearance P o ρ B) (bp : 0 < B) (size : ‖p‖ ≤ B) :
    ⟪n,p⟫ < d P o a-r := by
  have h := g.radial.project G.region g.mem G.left G.base g.unit g.image
  have vo := Long.see cl (show dist o (o+p) ≤ B by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left];exact size)
    (show dist o o ≤ B by rw [dist_self];exact bp.le)
  rw [g.radial.direct G.base vo,← sub_sub,sub_self,zero_sub,inner_neg_right,d_symm P a o] at h
  linarith only [h,g.miss]

theorem Probe.cost (g : Probe P o a p n M r) (G : Sweep P o a b u v r s F f)
    (cl : Clearance P o ρ B) (bp : 0 < B) (size : ‖p‖ ≤ B) (dp : 0 < d P o a) :
    ⟪n,p⟫+min B (d P o a)*(1-⟪n,u⟫) < d P o a-r := by
  let k := min B (d P o a)
  have kp := lt_min bp dp
  have kb : k ≤ B := min_le_left _ _
  have inner : ∀ z : ℝ, 0 ≤ z → z < k → o+z • u ∈ interior P := by
    intro z zp zk
    apply cl.open_ball
    rw [mem_ball,dist_comm,Long.raydist G.unitU zp]
    exact zk.trans_le kb
  obtain ⟨hm,_,h⟩ := G.radial.truncate G.region G.base G.left G.dirU kp (min_le_right _ _) inner
  have vis := Long.see cl (show dist o (o+p) ≤ B by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left];exact size)
    ((Long.raydist (o := o) G.unitU kp.le).trans_le kb)
  have w := g.radial.project G.region g.mem G.left hm g.unit g.image
  rw [g.radial.direct hm vis,add_sub_add_left_eq_sub,inner_sub_right,real_inner_smul_right,d_symm P a] at w
  linarith only [w,h,g.miss]

theorem large (G : Sweep P o a b u v r s F f) (cl : Clearance P o ρ B)
    (hp : 0 < ρ) (hr : 0 ≤ r) (hl : 0 < l) (lb : l ≤ B)
    (h : Passage P o q e t) (lt : l < t) (hc : 0 ≤ c)
    (bound : d P a q ≤ r-ρ-c*t) (miss : o+l • e ∉ geoDisk P a r) :
    ∃ n M, Probe P o a (l • e) n M r ∧ c < ⟪n,e⟫ := by
  have mem : o+l • e ∈ P := cl.inner (by rw [mem_closedBall,dist_comm,Long.raydist h.unit hl.le];exact lb)
  obtain ⟨M,rad,n,hn,en,out⟩ := Long.miss_dir G.region mem G.left hr miss
  refine ⟨n,M,⟨mem,rad,hn,en,out⟩,?_⟩
  have hv : Visible P (o+l • e) q := by
    have w := (line_between o q (show l/t ∈ timeSet from
      ⟨div_nonneg hl.le h.pos.le,(div_le_one h.pos).mpr lt.le⟩)).mem_segment
    rw [linePt,h.ray,smul_smul,div_mul_cancel₀ _ h.pos.ne'] at w
    exact visible_iff.mpr (((convex_segment o q).segment_subset w
      (right_mem_segment ℝ o q)).trans (visible_iff.mp h.vis))
  have w := rad.project G.region mem G.left h.mem hn en
  rw [rad.direct h.mem hv,← sub_sub,h.ray,← sub_smul,real_inner_smul_right] at w
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr lt.le)
  linarith only [out,bound,w,hp,mul_nonneg hc hl.le]

theorem small (G : Sweep P o a b u v r s F f) (cl : Clearance P o ρ B)
    (hp : 0 < ρ) (hr : 0 ≤ r) (hz : 0 < d P o a-r)
    (h : Passage P o q e t) (tl : t ≤ l) (lb : l ≤ B) (hc : 0 ≤ c)
    (bound : d P a q ≤ r-ρ-c*t) (short : l ≤ 2*ρ+c*l) :
    o+l • e ∈ geoDisk P a r := by
  have vis := Long.see cl (show dist o o ≤ B by rw [dist_self];linarith only [h.pos,tl,lb])
    ((Long.raydist (o := o) h.unit (h.pos.le.trans tl)).trans_le lb)
  by_contra miss
  have sm := small_miss G.region G.left vis h.unit h.ray (add_sub_cancel_left o (l • e))
    h.pos.le tl hr bound miss
  have hu := G.radial.project G.region G.base G.left h.mem G.unitU G.dirU
  rw [h.image G.radial,real_inner_smul_right] at hu
  have dot := real_inner_le_norm u e
  rw [G.unitU,h.unit,mul_one] at dot
  have low : ρ < (1-c)*t := by
    linarith only [hu,bound,hz,mul_le_mul_of_nonneg_left dot h.pos.le]
  have pos := pos_of_mul_pos_left (hp.trans low) h.pos.le
  linarith only [mul_lt_mul_of_pos_left sm pos,short,
    mul_lt_mul_of_pos_left low (show 0 < 1+c by linarith)]

#print axioms Probe.cost
#print axioms small
end Piercing.Right

import CoreGeometry
import Margins
open Set Metric
namespace Piercing.Simplified
variable {P : Set Plane} {o p q c w : Plane} {t r R m D : ℝ} {F : Plane → Plane}

theorem chord (ball : closedBall o R ⊆ P) (hp : dist o p ≤ R) (hq : dist o q ≤ R) :
    Visible P p q := by
  apply visible_iff.mpr
  apply Subset.trans _ ball
  apply (convex_closedBall o R).segment_subset <;> rwa [mem_closedBall,dist_comm]

theorem short_image (g : SimpleRegion P) (ho : o ∈ P) (hq : q ∈ P)
    (ball : closedBall o R ⊆ P) (rad : Radial P o F) (low : ‖F q‖ ≤ R) :
    q-o = F q := by
  rw [rad.norm g ho hq] at low
  have b := (euclidean_le g ho hq).trans low
  exact (rad.direct hq (chord ball (by rw [dist_self]; exact dist_nonneg.trans b) b)).symm

/-- Select a point on the actual path. Any such crossing suffices. -/
theorem cut_on_path (g : SimpleRegion P) (ball : closedBall o R ⊆ P)
    (hc : c ∈ P) (hq : q ∈ P) (low : dist o q ≤ R) :
    ∃ w ∈ P, dist o w ≤ R ∧ dist q w + d P w c = d P q c ∧ (w=c ∨ dist o w = R) := by
  rcases le_total (dist o c) R with h|h
  · exact ⟨c,hc,h,by rw [d_self hc,add_zero,(chord ball low h).eq_dist],Or.inl rfl⟩
  obtain ⟨f,hf⟩ := exists_geodesic g hq hc
  obtain ⟨a,ha,he⟩ := intermediate_value_Icc zero_le_one
    (show ContinuousOn (fun t => dist o (f t)) timeSet from
      (show Continuous (fun z : Plane => dist o z) by fun_prop).comp_continuousOn (hf.continuous g))
    (show R ∈ Icc (dist o (f 0)) (dist o (f 1)) by rw [hf.start,hf.finish];exact ⟨low,h⟩)
  change dist o (f a) = R at he
  have e := hf.split start_mem ha end_mem ha.1 ha.2
  rw [hf.start,hf.finish,(chord ball low he.le).eq_dist] at e
  exact ⟨f a,hf.inside ha,he.le,e,Or.inr he⟩

theorem chord_identity (e : q-o = t • (p-o)) :
    t*dist p w^2 = dist q w^2-(1-t)*dist o w^2+dist o p^2*t*(1-t) := by
  rw [← dist_sub_right p w o,← dist_sub_right q w o,e,dist_comm o w,dist_comm o p,
    dist_eq_norm,dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_sq_real (p-o),
    norm_sub_sq_real (t • (p-o)),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left]
  ring

/-- The general short crossing lemma includes t = 1. No support, gap, or
    minimizer conditions occur, and the point q need not be given visible. -/
theorem short_path (g : SimpleRegion P) (ho : o ∈ P) (hc : c ∈ P) (hq : q ∈ P)
    (ball : closedBall o R ⊆ P) (rad : Radial P o F) (hp : dist o p ≤ R)
    (ray : F q = t • (p-o)) (ht : 0 < t) (ht' : t ≤ 1)
    (miss : r < d P o c) (hD : 0 < D) (near : D ≤ r) (far : D ≤ R)
    (hm : 0 ≤ m) (margin : d P c q ≤ r-m)
    (budget : dist o p^2*t*(1-t) ≤ m*(2*D-m)) : p ∈ geoDisk P c r := by
  have len : ‖F q‖ = t*dist o p := by
    rw [ray,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm,dist_comm p]
  have low := (mul_le_of_le_one_left dist_nonneg ht').trans hp
  have e := (short_image g ho hq ball rad (len.trans_le low)).trans ray
  have eq : dist o q = t*dist o p := by
    rw [dist_comm,dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm,dist_comm p]
  obtain ⟨w,hw,b,split,alt⟩ := cut_on_path g ball hc hq (eq.trans_le low)
  let a := r-d P w c
  have hq' : dist q w ≤ a-m := by
    unfold a
    rw [d_symm P q c] at split
    linarith only [margin,split]
  have ha : 0 ≤ a := by linarith only [hm,hq',dist_nonneg (x:=q) (y:=w)]
  have h0 : a ≤ dist o w := by
    rw [← (chord ball (by rw [dist_self];exact hD.le.trans far) b).eq_dist]
    unfold a
    linarith only [d_triangle g ho hw hc,miss]
  have bound : dist o p^2*t*(1-t) ≤ m*(2*a-m)+(1-t)*(dist o w^2-a^2) := by
    rcases alt with h|h
    · have hn : D ≤ a := by unfold a;rw [h,d_self hc,sub_zero];exact near
      linarith only [budget,mul_le_mul_of_nonneg_left hn hm,
        mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr (pow_le_pow_left₀ ha h0 2))]
    rw [h] at h0 ⊢
    exact cut_margin ht ht' dist_nonneg hp far hm budget
      (by linarith only [dist_triangle o q w,eq,h,hq']) h0
  have hit := chord_hit ht ha dist_nonneg hq' (chord_identity e) bound
  have v := chord ball hp b
  have pm : p ∈ P := by simpa using v start_mem
  rw [← v.eq_dist,d_symm] at hit
  have tr := d_triangle g hc hw pm
  rw [d_symm P c w] at tr
  unfold a at hit
  exact (disk_iff g hc (hD.le.trans near)).mpr ⟨pm,by linarith only [hit,tr]⟩

#print axioms short_path
end Piercing.Simplified

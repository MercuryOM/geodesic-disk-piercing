import LowSpec
import LowReach
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Low
open Grid (base base_pos)
open Long (Gate edge)
open Fix (X Y)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H σ q : ℝ} {F : Plane → Plane} {u v w a z x e n : Plane} {i j l : ι} {r : Row}

open Grid (place rescale)
open Cap (vec)
variable {m : Plane}
def site (r : Row) (m : Plane) (σ : ℝ) (i : Fin 4) :=
  vec m (r.site i).1 (σ*(r.site i).2)

theorem site_sq (hm : ‖m‖ = 1) (hs : |σ| = 1) (i : Fin 4) :
    ‖site r m σ i‖^2 = ((r.site i).1:ℝ)^2+((r.site i).2:ℝ)^2 := by
  rw [site,vec,Grid.norm_pair hm,mul_pow,← sq_abs σ,hs,one_pow,one_mul]

theorem hit_site (hm : ‖m‖ = 1) (hs : |σ| = 1) (ha : ‖a‖ = 1)
    {d R : ℝ} (hr : 0 ≤ R) (h : Hit r (X m a) (Y m σ a) d R) :
    ∃ i, dist (d • a) (site r m σ i) ≤ R := by
  obtain ⟨i,h⟩ := h
  refine ⟨i,Grid.accept_dist ha hr ?_ (site_sq hm hs i) h⟩
  rw [site,vec,inner_add_right,real_inner_smul_right,real_inner_smul_right,Grid.dot_turn,X,Y]
  ring


theorem site_in (hm : ‖m‖ = 1) (hs : |σ| = 1) (hq : 0 < q)
    (rad : (r.rad:ℝ) ≤ q*B) (v : Verified r) (i : Fin 4) (cfg : Config r H) :
    q⁻¹ • site r m σ i ∈ room m n H B ρ := by
  apply ball
  obtain ⟨_,_,v⟩ := v
  rw [certified,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  have hv : ((r.site i).1:ℝ)^2+((r.site i).2:ℝ)^2 ≤ (r.rad:ℝ)^2 := by exact_mod_cast (v.1.1 i).1
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hq),inv_mul_le_iff₀ hq]
  have hr : 0 ≤ (r.rad:ℝ) := by
    by_contra! h
    linarith only [cfg.rad,base_pos,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-H by linarith only [cfg.hh]) h.le]
  apply le_trans _ rad
  apply le_of_sq_le_sq _ hr
  rw [site_sq hm hs]
  exact hv

theorem disk (g : Minimum P C R o ρ) (hF : Radial P o F) (safe : Safe P o m n H B ρ)
    (hm : ‖m‖ = 1) (hs : |σ| = 1) (hq : 0 < q) (eq : q*ρ = M)
    (cfg : Config r H) (rad : (r.rad:ℝ) ≤ q*B) (hp : 0 < B)
    (hn : ‖n‖ = 1) (hn' : r.strong = false → n = σ • Grid.turn m)
    (v : Verified r) (ha : ‖a‖ = 1) (dir : F (C i) = d P o (C i) • a)
    (s : Spec r (X m a) (Y m σ a) (q*d P o (C i)) (q*R i)) :
    ∃ j, place o q (site r m σ j) ∈ geoDisk P (C i) (R i) := by
  obtain ⟨D,reach,near,far⟩ := sound s v
  have hr := g.positive.le.trans (g.radii i)
  have hin := fun j => site_in (n := n) (H := H) (ρ := ρ) hm hs hq rad v j cfg
  have hD := div_pos (base_pos.trans_le reach.1) hq
  have tri := point cfg hm ha hn hn' hq eq rad reach
  have inner := fun l (hl : 0 ≤ l) (hl' : l < D/q) => safe.inner (along tri hp hl hl')
  rcases le_total (q*d P o (C i)) D with lo|lo
  · obtain ⟨j,hj⟩ := hit_site hm hs ha (mul_nonneg hq.le hr) (near lo)
    refine ⟨j,?_⟩
    have endpt : d P o (C i) • a ∈ room m n H B ρ := by
      rcases ((le_div_iff₀ hq).mpr (show d P o (C i)*q ≤ D by rwa [mul_comm])).eq_or_lt with ht|ht
      · rwa [ht]
      exact interior_subset (along tri hp (d_nonneg P o (C i)) ht)
    have vis := safe.see endpt (hin j)
    have hd := rescale (o := o) hq hj
    by_cases hc : C i = o
    · have e : d P o (C i) = 0 := by rw [hc,d_self g.origin]
      rw [e,zero_smul,add_zero] at vis hd
      apply (disk_iff g.region (g.centers i) hr).mpr
      exact ⟨safe _ (hin j),by rw [hc,place,vis.eq_dist];exact hd⟩
    have hd0 := (dist_pos.mpr (Ne.symm hc)).trans_le (euclidean_le g.region g.origin (g.centers i))
    apply hF.far_hit g.region g.origin (g.centers i) dir hd0 le_rfl _ hr vis
    · simpa only [place,sub_sub_cancel] using hd
    intro l hl hlt
    exact inner l hl (hlt.trans_le ((le_div_iff₀ hq).mpr (by rwa [mul_comm])))
  have le : D/q ≤ d P o (C i) := (div_le_iff₀ hq).mpr (by rwa [mul_comm])
  obtain ⟨j,hj⟩ := hit_site hm hs ha (by linarith only [reach.1,s.first]) far
  refine ⟨j,hF.far_hit g.region g.origin (g.centers i) dir hD le inner hr (safe.see tri (hin j)) ?_⟩
  apply rescale hq
  rw [mul_sub q, mul_div_cancel₀ _ hq.ne',mul_sub]
  exact hj

#print axioms disk
end Piercing.Low



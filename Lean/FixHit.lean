import FixTri
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Fix
open Cap (vec Tri Safe Shape)
open Grid (base_pos place rescale)
variable {P : Set Plane} {o m a z : Plane} {σ b c t k ρ B q l : ℝ} {r : Row}

theorem strict_prefix (h : Safe P o m ρ k c t b) (hp : 0 < ρ) (hb : 0 < b)
    (hz : B • a ∈ Tri m ρ k c t b) (hl : 0 ≤ l) (hlt : l < B) :
    o+l • a ∈ interior P := by
  let S (u : Plane) (d : ℝ) := {x : Plane | ⟪u,x-o⟫ < d}
  have op (u d) : IsOpen (S u d) := isOpen_lt (by fun_prop) (by fun_prop)
  have i {u : Plane} {d : ℝ} (hd : 0 < d) (hu : ⟪u,B • a⟫ ≤ d) : o+l • a ∈ S u d := by
    change ⟪u,o+l • a-o⟫ < d
    rw [add_sub_cancel_left,real_inner_smul_right]
    rw [real_inner_smul_right] at hu
    rcases le_or_gt ⟪u,a⟫ 0 with x|x
    · exact (mul_nonpos_of_nonneg_of_nonpos hl x).trans_lt hd
    exact (mul_lt_mul_of_pos_right hlt x).trans_le hu
  have ho := (op ((-k) • m) ρ).inter ((op (vec m t (-c)) (b*ρ)).inter (op (vec m t c) (b*ρ)))
  refine interior_maximal ?_ ho ⟨i hp hz.1,i (mul_pos hb hp) hz.2.1,i (mul_pos hb hp) hz.2.2⟩
  rintro x ⟨l,u,v⟩
  have hx := h (x-o) ⟨l.le,u.le,v.le⟩
  rwa [add_sub_cancel] at hx

variable {ι : Type} {C : ι → Plane} {R : ι → ℝ} {i : ι} {F : Plane → Plane}
    {U V D : ℝ}

theorem disk (g : Minimum P C R o ρ) (hF : Radial P o F) (safe : Safe P o m ρ k c t b)
    (h : Shape k c t b) (hm : ‖m‖ = 1) (hs : |σ| = 1) (hq : 0 < q) (eq : q*ρ = M)
    (v : Verified r) (ha : ‖a‖ = 1) (dir : F (C i) = d P o (C i) • a)
    (s : Spec r k c t b U V (X m a) (Y m σ a) D (q*d P o (C i)) (q*R i)) :
    ∃ j, place o q (site r m σ j) ∈ geoDisk P (C i) (R i) := by
  obtain ⟨B,reach,near,far⟩ := sound s v
  have hp := g.positive
  have hr := hp.le.trans (g.radii i)
  have hb : 0 < b := by linarith only [h.rad]
  have hin := site_in h hm hp hs hq eq v
  have pr {l : ℝ} := prefix_in (l := l) hs h hq eq reach
  have bd : q*(B/q) ≤ B := by rw [mul_div_cancel₀ _ hq.ne']
  have hB := div_pos (base_pos.trans_le reach.1) hq
  have tri := pr hB.le bd
  have inner := fun l (hl : 0 ≤ l) (hl' : l < B/q) => strict_prefix safe hp hb tri hl hl'
  rcases le_total (q*d P o (C i)) B with lo|lo
  · obtain ⟨j,hj⟩ := hit_site hm hs ha (mul_nonneg hq.le hr) (near lo)
    refine ⟨j,?_⟩
    have endpt := pr (d_nonneg P o (C i)) lo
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
  have le : B/q ≤ d P o (C i) := (div_le_iff₀ hq).mpr (by rwa [mul_comm])
  obtain ⟨j,hj⟩ := hit_site hm hs ha (by linarith only [reach.1,s.first]) far
  refine ⟨j,hF.far_hit g.region g.origin (g.centers i) dir hB le inner hr (safe.see tri (hin j)) ?_⟩
  apply rescale hq
  rw [mul_sub q, mul_div_cancel₀ _ hq.ne',mul_sub]
  exact hj

#print axioms disk
end Piercing.Fix



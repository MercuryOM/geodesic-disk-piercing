import Translate
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Grid

def turn (v : Plane) := pt (-v 1) (v 0)

theorem dot_turn (u v : Plane) : ⟪u,turn v⟫ = det2 v u := by
  rw [dot_xy]
  change u 0 * (-v 1) + u 1 * v 0 = _
  unfold det2
  ring

theorem norm_turn (v : Plane) : ‖turn v‖ = ‖v‖ := by
  have e : ‖turn v‖^2 = ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,dot_xy,dot_xy]
    change (-v 1)*(-v 1)+v 0*v 0 = _
    ring
  nlinarith [norm_nonneg v,norm_nonneg (turn v)]

def sites (r : Row) (v : Plane) : Fin 4 → Plane :=
  ![(-(r.a:ℝ)) • v,(r.b:ℝ) • v,(r.c:ℝ) • v + (r.e:ℝ) • turn v,
    (r.c:ℝ) • v + (-(r.e:ℝ)) • turn v]

variable {r : Row} {u v : Plane} {x R : ℝ}

theorem norm_axis (hv : ‖v‖ = 1) (a : ℝ) : ‖a • v‖^2 = a^2 := by
  rw [norm_smul,Real.norm_eq_abs,hv,mul_one,sq_abs]

theorem norm_pair (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • v + b • turn v‖^2 = a^2 + b^2 := by
  rw [norm_add_sq_real,norm_axis hv,norm_axis ((norm_turn v).trans hv),real_inner_smul_left,
    real_inner_smul_right,dot_turn,det_same]
  ring

theorem sites_in (g : Good r) (hv : ‖v‖ = 1) (i : Fin 4) :
    ‖sites r v i‖ ≤ (r.K:ℝ) := by
  have e : ‖sites r v i‖^2 ≤ (r.K:ℝ)^2 := by
    fin_cases i
    · change ‖(-(r.a:ℝ)) • v‖^2 ≤ _
      rw [norm_axis hv,neg_sq];exact g.sa
    · change ‖(r.b:ℝ) • v‖^2 ≤ _
      rw [norm_axis hv];exact g.sb
    · change ‖(r.c:ℝ) • v + (r.e:ℝ) • turn v‖^2 ≤ _
      rw [norm_pair hv];exact g.sc
    · change ‖(r.c:ℝ) • v + (-(r.e:ℝ)) • turn v‖^2 ≤ _
      rw [norm_pair hv,neg_sq];exact g.sc
  nlinarith only [e,base_pos.trans_le g.hk]

theorem accept_dist {p : Plane} {a b : ℝ} (hu : ‖u‖ = 1) (hR : 0 ≤ R)
    (h1 : M*⟪u,p⟫ = a) (h2 : ‖p‖^2 = b) (h : Accept a b x R) :
    dist (x • u) p ≤ R := by
  unfold Accept at h
  rw [dist_eq_norm]
  have hd : ‖x • u - p‖^2 ≤ R^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos base_pos)
    rw [norm_sub_sq_real,norm_axis hu,real_inner_smul_left,h2]
    rw [← h1] at h
    linarith only [h]
  nlinarith only [hd,hR]

theorem hit_dist (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hR : 0 ≤ R)
    (h : Hit r (M*⟪u,v⟫) (M * |det2 v u|) x R) :
    ∃ i : Fin 4, dist (x • u) (sites r v i) ≤ R := by
  rcases h with a|b|c
  · refine ⟨0,accept_dist (p := (-(r.a:ℝ)) • v) hu hR ?_ ?_ a⟩
    · rw [real_inner_smul_right];ring
    · rw [norm_axis hv,neg_sq]
  · refine ⟨1,accept_dist (p := (r.b:ℝ) • v) hu hR ?_ (norm_axis hv _) b⟩
    rw [real_inner_smul_right];ring
  rcases le_total 0 (det2 v u) with h1|h1
  · refine ⟨2,accept_dist (p := (r.c:ℝ) • v + (r.e:ℝ) • turn v)
      hu hR ?_ (norm_pair hv _ _) c⟩
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,dot_turn,abs_of_nonneg h1]
    ring
  refine ⟨3,accept_dist (p := (r.c:ℝ) • v + (-(r.e:ℝ)) • turn v)
      hu hR ?_ ?_ c⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,dot_turn,abs_of_nonpos h1]
    ring
  rw [norm_pair hv,neg_sq]

#print axioms sites_in
#print axioms hit_dist
end Piercing.Grid

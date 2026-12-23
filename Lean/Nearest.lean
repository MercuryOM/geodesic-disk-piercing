import EdgeExclude
open Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Long

def Fence (u v : Plane) (ρ Z : ℝ) (q : Plane) :=
  0 ≤ det2 q u ∧ 0 ≤ det2 v q ∧ 4*ρ ≤ Z+3*max 0 (max ⟪u,q⟫ ⟪v,q⟫)

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B Z : ℝ} {F : Plane → Plane} {u v w x p : Plane} {i : ι}

theorem exterior (s : Hard P C R o ρ B F u v w i x) (hk : gapK u v < 0.13)
    (out : o+Z • p ∉ P) (he : ‖p‖ = 1) (h0 : B < Z) (h4 : Z < 4*ρ)
    (hs : ρ*Z < B^2) (low : B < 3*ρ → Z < 3.2*ρ) :
    0 < det2 p u ∧ 0 < det2 v p ∧
      4*ρ < Z*(1+3*max 0 (max ⟪u,p⟫ ⟪v,p⟫)) := by
  have S := s.supported
  have hp := S.minimum.positive
  have hB := hp.trans S.clearance.strict
  have z := hB.trans h0
  have hz := S.clearance.strict.trans h0
  have cut : CutRay P o p Z := by
    intro l hl hv
    by_contra! hn
    apply out
    have h := hv (show Z/l ∈ timeSet from ⟨div_nonneg z.le hl.le,(div_le_one hl).mpr hn.le⟩)
    rwa [linePt,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hl.ne'] at h
  have hl := Real.sqrt_pos.mpr (mul_pos hp z)
  have hb : Real.sqrt (ρ*Z) ≤ B := (Real.sqrt_le_iff).mpr ⟨hB.le,hs.le⟩
  have eq := Real.sq_sqrt (mul_pos hp z).le
  have xy : 0 < det2 p u ∧ 0 < det2 v p := by
    rcases le_or_gt (3*ρ) B with a|a
    · exact strict_cut s hk he cut h0 h4 hl hb eq (radius_big s a)
        (by linarith) (edge_big hp hz.le h4.le eq)
    exact strict_cut s hk he cut h0 h4 hl hb eq (fun i _ => S.minimum.radii i)
      S.clearance.strict.le (edge_small hp hz.le (low a).le eq)
  refine ⟨xy.1,xy.2,?_⟩
  have fan : InFan u v (-p) := by
    rw [fan_iff S.surrounds.1,dnegR,dnegL,← det_flip p u,← det_flip v p]
    exact ⟨xy.1.le,xy.2.le⟩
  have H := S.minimum.directions S.radial
  have one {y} (hy : y ∈ activeSet P C R o ρ F) : ⟪y,p⟫ ≤ 1 := by
    simpa only [H.units _ hy,he,mul_one] using real_inner_le_norm y p
  by_contra! hn
  have vis := S.long_ray s.failed he fan
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
    (lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) (le_max_left _ _))
    (max_le zero_le_one (max_le (one S.first) (one S.second))) z.le hn
  exact out (by simpa using vis end_mem)

theorem nearest (s : Hard P C R o ρ B F u v w i x) (hk : gapK u v < 0.13)
    (h : p ∈ frontier P) (ep : dist o p = B) : Fence u v ρ B (p-o) := by
  have S := s.supported
  have hp := S.minimum.positive
  have hB := hp.trans S.clearance.strict
  let L := if B < 3*ρ then 3.2*ρ else 4*ρ
  have hL : B < L := by unfold L;split <;> linarith [s.close]
  let A := {z : Plane | dist o z < L ∧ ρ*dist o z < B^2}
  have op : IsOpen A := by
    unfold A
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  have pa : p ∈ A := by
    change dist o p < L ∧ ρ*dist o p < B^2
    rw [ep]
    exact ⟨hL,by linarith only [mul_lt_mul_of_pos_right S.clearance.strict hB]⟩
  have pc : p ∈ closure (A ∩ Pᶜ) := by
    have h' : p ∈ frontier Pᶜ := by rwa [frontier_compl]
    apply _root_.mem_closure_iff.mpr
    intro U hU pU
    obtain ⟨z,⟨a,b⟩,g⟩ := _root_.mem_closure_iff.mp h'.1 _ (hU.inter op) ⟨pU,pa⟩
    exact ⟨z,a,b,g⟩
  let T := {z : Plane | Fence u v ρ (dist o z) (z-o)}
  have hT : IsClosed T := by
    unfold T Fence det2
    simp only [ofPred_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le | fun_prop
  rw [← ep]
  suffices A ∩ Pᶜ ⊆ T from closure_minimal this hT pc
  rintro z ⟨⟨az,bz⟩,hz⟩
  have h0 : B < dist o z := lt_of_not_ge (fun le => hz (S.clearance.inner
    (by rwa [mem_closedBall,dist_comm])))
  have ne : z ≠ o := fun e => hz (e.symm ▸ S.minimum.origin)
  have e := dir_mul ne
  have out : o+dist o z • unitDir o z ∉ P := by rwa [e,add_sub_cancel]
  have hi : dist o z < 4*ρ := az.trans_le (by unfold L;split <;> linarith)
  obtain ⟨a,b,g⟩ := exterior s hk out (norm_unit ne) h0 hi bz
    (by intro h;simpa only [L,ite_eq_left h] using az)
  have pos := (hB.trans h0).le
  change Fence u v ρ (dist o z) (z-o)
  unfold Fence
  rw [← e,det_smul_l]
  refine ⟨mul_nonneg pos a.le,?_,?_⟩
  · rw [det_flip v,det_smul_l,det_flip _ v,mul_neg,neg_neg];exact mul_nonneg pos b.le
  rw [real_inner_smul_right,real_inner_smul_right]
  rw [mul_add,mul_one,mul_left_comm (dist o z) 3,mul_max_of_nonneg _ _ pos,
    mul_zero,mul_max_of_nonneg _ _ pos] at g
  exact g.le

#print axioms nearest
end Piercing.Long


import Gate
open Set
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o u v x n y z : Plane} {ρ B H R : ℝ}

theorem high_det (hu : ‖u‖ = 1) (hx : ‖x‖ = 1) (h : |⟪x,u⟫| ≤ H)
    (sg : 0 ≤ det2 x u) : Real.sqrt (1-H^2) ≤ det2 x u := by
  have g := unit_lagrange hu hx
  have p := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,real_inner_comm u x] at p
  exact (Real.sqrt_le_iff).mpr ⟨sg,by linarith⟩

theorem Wall.gate (W : Wall P o u v ρ) (cl : Clearance P o ρ B)
    (low : Filled P o u v (15/4*ρ)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hx : ‖x‖ = 1) (hf : InFan u v (-x)) (hl : 0 ≤ H) (hh : H ≤ 1/2)
    (ax : |⟪x,u⟫| ≤ H) (bx : |⟪x,v⟫| ≤ H) :
    ∃ n : Plane, (n = -Basis.turn x ∨ n = Basis.turn x) ∧
      ∀ p ∈ Gate x n H B (15/4*ρ), o+p ∈ P := by
  obtain ⟨y,hy,_,sur,h⟩ := W
  have signs := opposed_fan sur.1 hf
  have up := high_det hu hx ax signs.1
  have down : Real.sqrt (1-H^2) ≤ det2 v x :=
    high_det hx hv (by rw [real_inner_comm];exact bx) signs.2
  have turn := (Basis.norm_turn x).trans hx
  have ell {m p z : Plane} (hp : p ∈ Gate x m H B (15/4*ρ))
      (out : o+p ∉ P) (hz : ‖z‖ = 1) (eq : ‖p‖ • z = p)
      (a : -H ≤ ⟪x,z⟫) (b : edge H ≤ ⟪m,z⟫) : False := by
    have h1 := hp.2 z hz a b
    have h2 := congrArg (fun q => ⟪z,q⟫) eq
    change ⟪z,‖p‖ • z⟫ = ⟪z,p⟫ at h2
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hz,one_pow,mul_one] at h2
    exact out (cl.inner (by rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,h2];exact h1))
  rcases h with ⟨gt,F⟩|⟨gt,F⟩
  · refine ⟨-Basis.turn x,.inl rfl,?_⟩
    intro p hp
    by_contra out
    have ne : p ≠ 0 := by
      rintro rfl
      exact out (low _ (by simpa using (InFan.left u v).smul (le_refl (0:ℝ))) hp.1)
    let a := NormedSpace.normalize p
    have ha : ‖a‖ = 1 := NormedSpace.norm_normalize ne
    have eq : ‖p‖ • a = p := NormedSpace.norm_smul_normalize _
    rcases sur.cover p with f|f|f
    · exact out (low _ f hp.1)
    · have fa : InFan v y a := f.smul (inv_nonneg.mpr (norm_nonneg _))
      have h1 := ((fan_iff sur.2.1).mp fa).1
      apply ell hp out ha eq (forward hv ha bx (mul_nonneg signs.2 h1))
      apply high_on_fan _ _ hv hy ha fa hl hh
      · rw [inner_neg_left,real_inner_comm v (Basis.turn x),Basis.dot_turn,← det_flip v x]
        exact (edge_le hl).trans down
      apply dot_cap (by rw [norm_neg];exact turn) hu hy _ gt.le hl hh
      rw [inner_neg_left,neg_neg,real_inner_comm u (Basis.turn x),Basis.dot_turn]
      exact up
    exact out (F _ f hp.1)
  refine ⟨Basis.turn x,.inr rfl,?_⟩
  intro p hp
  by_contra out
  have ne : p ≠ 0 := by
    rintro rfl
    exact out (low _ (by simpa using (InFan.left u v).smul (le_refl (0:ℝ))) hp.1)
  let a := NormedSpace.normalize p
  have ha : ‖a‖ = 1 := NormedSpace.norm_normalize ne
  have eq : ‖p‖ • a = p := NormedSpace.norm_smul_normalize _
  rcases sur.cover p with f|f|f
  · exact out (low _ f hp.1)
  · exact out (F _ f.swap hp.1)
  have fa : InFan y u a := f.smul (inv_nonneg.mpr (norm_nonneg _))
  have h1 := ((fan_iff sur.2.2).mp fa).2
  have h2 : 0 ≤ det2 u x*det2 u a := by
    rw [det_flip u x,det_flip u a,neg_mul_neg];exact mul_nonneg signs.1 h1
  apply ell hp out ha eq (forward hu ha ax h2)
  apply high_on_fan _ _ hu hy ha fa.swap hl hh
  · rw [real_inner_comm u (Basis.turn x),Basis.dot_turn];exact (edge_le hl).trans up
  apply dot_cap turn hv hy _ gt.le hl hh
  rw [real_inner_comm v (Basis.turn x),Basis.dot_turn,← det_flip v x]
  exact down

#print axioms Wall.gate
end Piercing.Long


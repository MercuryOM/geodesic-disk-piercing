import Expand
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Long
variable {P : Set Plane} {o a b u v p n : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {r s R B ρ : ℝ}

theorem fill_to (G : Sweep P o a b u v r s F f)
    (hd : det2 u v ≠ 0) (hf : InFan u v p) (hl : ‖p‖ ≤ B)
    (cl : Clearance P o ρ B) {δ : ℝ} (hδ : 0 < δ)
    (block : ∀ z : Plane, z ∈ P → Visible P o z → ‖z-o‖ ≤ R →
      Visible P (o+p) z → d P a z+d P b z ≤ d P a b+2*δ → False) :
    Filled P o u v R := by
  have init : Filled P o u v B := by
    intro x _ hx
    apply cl.inner
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  rcases le_or_gt R B with z|z
  · exact fun x fx h => init x fx (h.trans z)
  have it (j : ℕ) : Filled P o u v (min R (B+j*δ)) := by
    induction j with
    | zero => simpa [min_eq_right z.le] using init
    | succ j ih =>
      have hs := fill_step G hd hf (le_min (hl.trans z.le) (hl.trans
        (le_add_of_nonneg_right (by positivity)))) hδ ih block
      intro x fx h
      rw [Nat.cast_succ] at h
      have h1 := h.trans (min_le_left _ _)
      have h2 := h.trans (min_le_right _ _)
      apply hs x fx
      rw [← min_add_add_right]
      exact le_min h1 (le_min (by linarith) (by linarith))
  obtain ⟨i,hi⟩ := exists_nat_gt ((R-B)/δ)
  rw [div_lt_iff₀ hδ] at hi
  exact fun x fx h => it i x fx (le_min h (h.trans (by linarith)))

theorem wall (G : Sweep P o a b u v r s F f)
    (hd : det2 u v ≠ 0) (hf : InFan u v p) (hl : ‖p‖ ≤ B)
    (cl : Clearance P o ρ B) (hb : d P o b-s = ρ)
    (mp : o+p ∈ P) (rad : Radial P (o+p) M)
    (hn : ‖n‖ = 1) (en : M a = d P (o+p) a • n) (miss : r < d P (o+p) a)
    (cost : ‖n+v‖*R ≤ ρ+⟪n,p⟫) : Filled P o u v R := by
  let δ := (d P (o+p) a-r)/3
  have hδ : 0 < δ := by unfold δ;linarith
  apply fill_to G hd hf hl cl hδ
  intro z hz vo hr vp he
  have left := rad.project G.region mp G.left hz hn en
  have right := G.radial.project G.region G.base G.right hz G.unitV G.dirV
  have e := (real_inner_le_norm (n+v) (z-o)).trans
    ((mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans cost)
  rw [rad.direct hz vp,← sub_sub,inner_sub_right] at left
  rw [G.radial.direct hz vo] at right
  rw [inner_add_left] at e
  unfold δ at he
  linarith only [he,e,left,right,hb,miss,G.meet]

#print axioms wall
end Piercing.Long


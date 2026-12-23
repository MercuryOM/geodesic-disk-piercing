import Branches
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o a b u v e j q : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {r s t : ℝ}

structure Passage (P : Set Plane) (o q e : Plane) (t : ℝ) : Prop where
  mem : q ∈ P
  unit : ‖e‖ = 1
  pos : 0 < t
  vis : Visible P o q
  ray : q-o = t • e

theorem Passage.image (h : Passage P o q e t) (hF : Radial P o F) :
    F q = t • e := (hF.direct h.mem h.vis).trans h.ray

theorem Passage.len (h : Passage P o q e t) : d P o q = t := by
  rw [h.vis.eq_dist,dist_comm,dist_eq_norm,h.ray,norm_smul,h.unit,
    Real.norm_eq_abs,abs_of_pos h.pos,mul_one]

/-- A second application of closed crossing on the remaining shortest
    subpath. The first auxiliary radius is just a signed distance difference. -/
theorem Sweep.after (H : Sweep P o a b u v r s F f)
    (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (hj : ‖j‖ = 1) (fan : InFan e v j) (hn : j=e ∨ det2 e v ≠ 0) :
    ∃ p l, Passage P o p j l ∧ d P q p+d P b p = d P b q := by
  rcases hn with rfl|hn
  · exact ⟨q,t,h,by rw [d_self h.mem,zero_add]⟩
  obtain ⟨g,hg⟩ := exists_geodesic H.region h.mem H.right
  have S : Sweep P o q b e v (d P b q-s) s F g := by
    refine ⟨H.region,H.base,h.mem,H.right,H.radial,hg,h.unit,H.unitV,?_,H.dirV,?_,?_⟩
    · rw [h.len]; exact h.image H.radial
    · rw [d_symm];linarith
    have tr := d_triangle H.region H.left h.mem H.base
    rw [d_symm P a o,d_symm P q o] at tr
    linarith only [tr,H.positive,H.meet,eq]
  obtain ⟨p,hp,l,hl,hv,er,es⟩ := S.closed_crossing hn hj fan
  rw [d_symm P q b] at es
  exact ⟨p,l,⟨hp,hj,hl,hv,er⟩,es⟩

def Guard (P : Set Plane) (o e v : Plane) (ρ c : ℝ) :=
  ∃ j n : Plane, ‖j‖ = 1 ∧ InFan e v j ∧ (j=e ∨ det2 e v ≠ 0) ∧
    ‖n‖ ≤ 1 ∧ c ≤ ⟪n,e⟫ ∧
    ∀ l : ℝ, 0 < l → Visible P o (o+l • j) → l*⟪n+v,j⟫ ≤ 2*ρ

theorem radial_sub (H : Radial P o F) (hp : SimpleRegion P) (ho : o ∈ P)
    {x y n : Plane} (hx : x ∈ P) (hy : y ∈ P) (hn : ‖n‖ ≤ 1) :
    ⟪n,F x⟫ - ⟪n,F y⟫ ≤ d P x y := by
  rw [← inner_sub_right]
  have h := real_inner_le_norm n (F x-F y)
  rw [← dist_eq_norm] at h
  exact h.trans ((mul_le_of_le_one_left dist_nonneg hn).trans (H.nonexpansive hp ho hx hy))

theorem Sweep.guard {ρ c : ℝ} (H : Sweep P o a b u v r s F f)
    (hs : d P o b-s = ρ) (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (guard : Guard P o e v ρ c) : d P a q ≤ r+ρ-c*t := by
  obtain ⟨j,n,hj,hf,hn,hN,hc,hb⟩ := guard
  obtain ⟨p,l,hp,he⟩ := H.after h eq hj hf hn
  have h1 := H.radial.project H.region H.base H.right hp.mem H.unitV H.dirV
  have h2 := radial_sub H.radial H.region H.base h.mem hp.mem hN
  have h3 := hb l hp.pos (by rw [← hp.ray,add_sub_cancel];exact hp.vis)
  rw [hp.image H.radial,real_inner_smul_right] at h1
  rw [h.image H.radial,hp.image H.radial,real_inner_smul_right,real_inner_smul_right] at h2
  rw [inner_add_left] at h3
  linarith only [h1,h2,h3,he,hs,eq,H.meet,mul_le_mul_of_nonneg_left hc h.pos.le]

#print axioms Sweep.after
#print axioms Sweep.guard
end Piercing


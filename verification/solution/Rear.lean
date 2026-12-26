import ShieldF
open Set
open scoped RealInnerProductSpace
namespace Piercing
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B c D : ℝ} {F : Plane → Plane} {u v w e f p n j : Plane}

theorem Supported.lower_arc (s : Supported P C R o ρ B F u v w) (hj : ‖j‖ = 1)
    (hf : InFan u v j) (hD : 0 ≤ D) (cost : D*⟪u+v,j⟫ ≤ 2*ρ) :
    o+D • j ∈ P := by
  obtain ⟨i,hi⟩ := s.first
  obtain ⟨l,hl⟩ := s.second
  obtain ⟨g,H⟩ := hi.sweep hl s.minimum s.radial
  obtain ⟨q,hq,t,ht,hv,eq,he⟩ := H.closed_crossing s.surrounds.1.ne' hj hf
  have a := s.radial.project H.region H.base H.left hq H.unitU H.dirU
  have b := s.radial.project H.region H.base H.right hq H.unitV H.dirV
  rw [s.radial.direct hq hv,eq,real_inner_smul_right] at a b
  have h : 2*ρ ≤ t*⟪u+v,j⟫ := by
    rw [inner_add_left]
    linarith only [a,b,hi.1,hl.1,he,H.meet]
  have hp : 0 < ⟪u+v,j⟫ :=
    pos_of_mul_pos_right ((show 0 < 2*ρ by linarith [s.minimum.positive]).trans_le h) ht.le
  have le := le_of_mul_le_mul_right (cost.trans h) hp
  have mem := hv (show D/t ∈ timeSet from ⟨div_nonneg hD ht.le,(div_le_one ht).mpr le⟩)
  rwa [linePt,eq,smul_smul,div_mul_cancel₀ _ ht.ne'] at mem

end Piercing

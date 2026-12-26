import TurnBound
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing
variable {P : Set Plane} {o u v e j f : Plane} {ρ c L D : ℝ}

theorem cut_exterior {y : Plane} (hy : y ∉ P) (ho : o ∈ P) :
    CutRay P o (unitDir o y) (dist o y) := by
  have ne : y ≠ o := fun h => hy (h.symm ▸ ho)
  intro l hl h
  by_contra! hn
  apply hy
  have hs : dist o y/l ∈ timeSet :=
    ⟨div_nonneg dist_nonneg hl.le,(div_le_one hl).mpr hn.le⟩
  have eq := ray_point hl (add_sub_cancel_left o (l • unitDir o y)) (dir_mul ne).symm
  exact eq.symm ▸ h hs

end Piercing

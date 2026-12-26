import CapShapeF
import PassageF
open Set
open scoped RealInnerProductSpace
namespace Piercing.Simplified
open Piercing.Cap
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w : Plane} {ρ B k : ℝ} {F : Plane → Plane}

theorem shape_F (hk : 1/4 ≤ k) (kt : k < 1/3) : Shape k 0.4 wing 6.3 := by
  have rad : 0 < 1-k^2 := by nlinarith
  have y := Real.sq_sqrt rad.le
  have yl : 0.94 ≤ Real.sqrt (1-k^2) := by nlinarith [Real.sqrt_pos.mpr rad]
  have yh : Real.sqrt (1-k^2) ≤ 0.96825 := by nlinarith
  have w := wing_bounds.1
  have wk := mul_le_mul w hk (by norm_num) (by linarith)
  refine ⟨hk,kt,rfl,by norm_num,by linarith,?_,?_,?_,by norm_num⟩
  · unfold wing;rw [Real.sq_sqrt (by norm_num)];norm_num
  · linarith only [sq_nonneg k,mul_le_mul wk yl (by norm_num) (by linarith)]
  linarith only [wk,yh]

theorem inside_F (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) (hk : 1/4 ≤ gapK u v) (kt : gapK u v < 1/3)
    (big : 3*ρ ≤ B) : Triangle o (midRay u v) ρ (gapK u v) ⊆ P := by
  let m := midRay u v
  have H := s.minimum.directions s.radial
  have hu := H.units _ s.first
  have hv := H.units _ s.second
  obtain ⟨hm,eu,ev⟩ := axes hu hv s.surrounds.1 kt
  obtain ⟨y,A,X,hy,p,cost⟩ := (shape_F hk kt).build
  rw [← hy] at eu ev
  let e := vec m A (-X)
  let f := vec m A X
  obtain ⟨a,b,dv,du,de⟩ := p.shields hm hu hv s.surrounds.1 eu ev (e:=e) (f:=f) rfl rfl
  rintro z ⟨rear,front⟩
  by_contra miss
  have ne : z ≠ o := fun h => miss (h.symm ▸ s.minimum.origin)
  have unit := norm_unit ne
  have value (n : Plane) : dist o z*⟪n,unitDir o z⟫ = ⟪n,z-o⟫ := by
    rw [← real_inner_smul_right,dir_mul ne]
  have bound (t : ℝ) (ht : |t|=1) : ⟪vec m wing (t*0.4),z-o⟫ ≤ 6.3*ρ := by
    rw [vec,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm (z-o) m,real_inner_comm (z-o) (Piercing.Basis.turn m),Piercing.Basis.dot_turn]
    have le := le_abs_self (t*det2 m (z-o))
    rw [abs_mul,ht,one_mul] at le
    change wing*⟪z-o,m⟫+0.4*|det2 m (z-o)| ≤ _ at front
    linarith only [front,le]
  apply fail
  apply common_F s hk big
  apply shield_plan a b s.surrounds.1 dv du de s.minimum.positive rfl (by norm_num)
    unit (cut_exterior miss s.minimum.origin)
  · rw [value]
    have g := p.cost eu ev (-1)
    rw [neg_one_mul,neg_one_mul] at g
    change ⟪(2*(0.4:ℝ)) • vec m A (-X)+u+v,z-o⟫ ≤ _
    rw [g,real_inner_smul_left]
    have t := bound (-1) (by norm_num)
    rw [neg_one_mul] at t
    linarith only [mul_le_mul_of_nonneg_left t p.xp.le,
      mul_le_mul_of_nonneg_right cost s.minimum.positive.le]
  · rw [value]
    have g := p.cost eu ev 1
    rw [one_mul,one_mul,add_right_comm] at g
    change ⟪(2*(0.4:ℝ)) • vec m A X+v+u,z-o⟫ ≤ _
    rw [g,real_inner_smul_left]
    have t := bound 1 (by norm_num)
    rw [one_mul] at t
    linarith only [mul_le_mul_of_nonneg_left t p.xp.le,
      mul_le_mul_of_nonneg_right cost s.minimum.positive.le]
  intro fan
  have low : dist o z*⟪u+v,unitDir o z⟫ ≤ 2*ρ := by
    have eq : u+v = (2:ℝ) • ((-gapK u v) • m) := by
      unfold m midRay gapK
      rw [← mul_smul,mul_neg,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),neg_smul,
        smul_inv_smul₀ (norm_ne_zero_iff.mpr (H.nonopp _ s.first _ s.second)),neg_neg]
    rw [value,eq,real_inner_smul_left,real_inner_smul_left,real_inner_comm (z-o) m]
    exact mul_le_mul_of_nonneg_left rear (by norm_num)
  have mem := s.lower_arc unit fan dist_nonneg low
  rw [dir_mul ne,add_sub_cancel] at mem
  exact miss mem

theorem complete_F [Finite ι] (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) (hk : 1/4 < gapK u v) (kt : gapK u v < 1/3)
    (bd : ρ/gapK u v ≤ B) (_b : B < 4*ρ) : HasPlan P c r o ρ F := by
  have big : 3*ρ ≤ B := by
    apply le_trans _ bd
    rw [le_div_iff₀ (by linarith : 0 < gapK u v)]
    linarith only [mul_lt_mul_of_pos_left kt s.minimum.positive]
  exact apply_F s fail hk.le kt bd (inside_F s fail hk.le kt big)

#print axioms inside_F
#print axioms complete_F
end Piercing.Simplified

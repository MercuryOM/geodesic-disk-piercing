import Data
import Mathlib.Geometry.Polygon.Basic
open Set
noncomputable section
namespace Piercing

/-- Half-open edges count each vertex once. No convexity or angle restrictions. -/
def SimpleRegion (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧ closure (interior P) = P ∧
  ∃ n : ℕ, 3 ≤ n ∧ ∃ g : Polygon Plane n, frontier P = g.boundary ℝ ∧
    ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
      g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u

private abbrev B : ℝ := M
private theorem pos : 0 < B := by norm_num [B,M]
private def eqv : Plane ≃ₜ (Fin 2 → ℝ) := PiLp.homeomorph 2 _
private theorem box_eq :
    square = eqv ⁻¹' (univ.pi fun _ : Fin 2 => Icc (-B) B) := by
  ext p
  simp only [square,mem_ofPred_eq,mem_preimage,mem_pi,mem_univ,true_implies,mem_Icc]
  rfl

theorem compact_square : IsCompact square := by
  rw [box_eq,eqv.isCompact_preimage]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private theorem inner_eq :
    interior square = eqv ⁻¹' (univ.pi fun _ : Fin 2 => Ioo (-B) B) := by
  rw [box_eq,← eqv.preimage_interior,interior_pi_set (finite_univ)]
  simp_rw [interior_Icc]

private theorem border (p : Plane) :
    p ∈ frontier square ↔
    (-B ≤ p 0 ∧ p 0 ≤ B) ∧ (-B ≤ p 1 ∧ p 1 ≤ B) ∧
      (p 1 = -B ∨ p 0 = B ∨ p 1 = B ∨ p 0 = -B) := by
  rw [frontier, compact_square.isClosed.closure_eq, inner_eq]
  simp only [mem_sdiff,square,mem_ofPred_eq,mem_preimage,mem_pi,mem_univ,true_implies,
    mem_Ioo,Fin.forall_fin_two]
  change ((-B ≤ p 0 ∧ p 0 ≤ B) ∧ (-B ≤ p 1 ∧ p 1 ≤ B)) ∧
    ¬ ((-B < p 0 ∧ p 0 < B) ∧ (-B < p 1 ∧ p 1 < B)) ↔ _
  grind

def quad : Polygon Plane 4 := ⟨![pt (-B) (-B),pt B (-B),pt B B,pt (-B) B]⟩
private def side (i : Fin 4) (t : ℝ) : Plane :=
  ![pt (2*B*t-B) (-B), pt B (2*B*t-B), pt (B-2*B*t) B, pt (-B) (B-2*B*t)] i

private theorem edge (i : Fin 4) (t : ℝ) : quad.edgePath ℝ i t = side i t := by
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module']
  apply PiLp.ext
  intro j
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j
  · change t * (B - (-B)) + (-B) = (2*B*t-B)
    ring
  · change t * ((-B) - (-B)) + (-B) = (-B)
    ring
  · change t * (B - B) + B = B
    ring
  · change t * (B - (-B)) + (-B) = (2*B*t-B)
    ring
  · change t * ((-B) - B) + B = (B-2*B*t)
    ring
  · change t * (B - B) + B = B
    ring
  · change t * ((-B) - (-B)) + (-B) = (-B)
    ring
  · change t * ((-B) - B) + B = (B-2*B*t)
    ring

private theorem simple (i j : Fin 4) (t u : ℝ) (ht : t ∈ Ico (0:ℝ) 1)
    (hu : u ∈ Ico (0:ℝ) 1) (he : quad.edgePath ℝ i t = quad.edgePath ℝ j u) :
    i = j ∧ t = u := by
  rw [edge,edge] at he
  have x := congrArg (fun p : Plane => p 0) he
  have y := congrArg (fun p : Plane => p 1) he
  have h := pos
  have t0 := mul_nonneg h.le ht.1
  have t1 := mul_lt_mul_of_pos_left ht.2 h
  have u0 := mul_nonneg h.le hu.1
  have u1 := mul_lt_mul_of_pos_left hu.2 h
  fin_cases i <;> fin_cases j <;> norm_num [side,pt,show M ≠ 0 by norm_num [M]] at x y ⊢
    <;> linarith



private theorem boundary_eq : frontier square = quad.boundary ℝ := by
  ext p
  rw [border,Polygon.boundary,mem_iUnion]
  simp_rw [Polygon.edgeSet_eq_image_edgePath,mem_image]
  have h := pos
  have hb : 0 < 2*B := by positivity
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩,e|e|e|e⟩
    · refine ⟨0,(p 0+B)/(2*B),⟨div_nonneg (by linarith) hb.le,(div_le_iff₀ hb).mpr (by linarith)⟩,?_⟩
      rw [edge]
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> (first | linarith | (field_simp; linarith))
    · refine ⟨1,(p 1+B)/(2*B),⟨div_nonneg (by linarith) hb.le,(div_le_iff₀ hb).mpr (by linarith)⟩,?_⟩
      rw [edge]
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> (first | linarith | (field_simp; linarith))
    · refine ⟨2,(B-p 0)/(2*B),⟨div_nonneg (by linarith) hb.le,(div_le_iff₀ hb).mpr (by linarith)⟩,?_⟩
      rw [edge]
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> (first | linarith | (field_simp; linarith))
    · refine ⟨3,(B-p 1)/(2*B),⟨div_nonneg (by linarith) hb.le,(div_le_iff₀ hb).mpr (by linarith)⟩,?_⟩
      rw [edge]
      apply PiLp.ext
      intro j
      fin_cases j <;> norm_num [side,pt] <;> (first | linarith | (field_simp; linarith))
  · rintro ⟨i,t,⟨ht,hu⟩,rfl⟩
    rw [edge]
    have hl := mul_nonneg h.le ht
    have hr := mul_le_mul_of_nonneg_left hu h.le
    fin_cases i <;> norm_num [side,pt] <;> constructor <;> constructor <;> linarith

theorem square_simple : SimpleRegion square := by
  refine ⟨compact_square,?_,?_,4,by decide,quad,boundary_eq,simple⟩
  · rw [inner_eq]
    refine ⟨0, ?_⟩
    intro i _
    change -B < (0:ℝ) ∧ (0:ℝ) < B
    exact ⟨neg_lt_zero.mpr pos,pos⟩
  · rw [inner_eq,← eqv.preimage_closure,closure_pi_set,box_eq]
    simp_rw [closure_Ioo (show -B ≠ B by linarith [pos])]

#print axioms square_simple
end Piercing



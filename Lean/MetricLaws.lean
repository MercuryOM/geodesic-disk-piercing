import Arc
open Set
open scoped ENNReal
noncomputable section
namespace Piercing

theorem length_self {P : Set Plane} {x : Plane} (hx : x ∈ P) : lengthDist P x x = 0 := by
  rw [length_visible, edist_self]
  intro t _
  simpa [linePt] using hx

theorem reverse_le (P : Set Plane) (x y : Plane) :
    lengthDist P y x ≤ lengthDist P x y := by
  refine le_iInf fun f => le_iInf fun ⟨hc,hm,h0,h1⟩ => ?_
  let u := fun t : ℝ => 1-t
  have hu : MapsTo u timeSet timeSet := fun t ht =>
    ⟨sub_nonneg.mpr ht.2,sub_le_self 1 ht.1⟩
  have hv : Continuous u := by unfold u; fun_prop
  refine iInf_le_of_le (f ∘ u) (iInf_le_of_le
    ⟨hc.comp hv.continuousOn hu,hm.comp hu,by simpa [u] using h1,by simpa [u] using h0⟩ ?_)
  exact eVariationOn.comp_le_of_antitoneOn f u (fun _ _ _ _ h => sub_le_sub_left h _) hu

theorem length_symm (P : Set Plane) (x y : Plane) :
    lengthDist P x y = lengthDist P y x := le_antisymm (reverse_le _ _ _) (reverse_le _ _ _)

theorem length_triangle (P : Set Plane) (x y z : Plane) :
    lengthDist P x z ≤ lengthDist P x y + lengthDist P y z := by
  unfold lengthDist
  simp only [ENNReal.iInf_add]
  refine le_iInf fun f => le_iInf fun ⟨cf,mf,f0,f1⟩ => ?_
  simp only [ENNReal.add_iInf]
  refine
    le_iInf fun g => le_iInf fun ⟨cg,mg,g0,g1⟩ => ?_
  let a := Icc (0:ℝ) (1/2)
  let b := Icc (1/2:ℝ) 1
  let u := fun t : ℝ => 2*t
  let v := fun t : ℝ => 2*t-1
  have mu : MapsTo u a timeSet := by
    rintro t ⟨ht,ht'⟩
    unfold u
    constructor <;> linarith
  have mv : MapsTo v b timeSet := by
    rintro t ⟨ht,ht'⟩
    unfold v
    constructor <;> linarith
  let h := fun t : ℝ => if t ≤ 1/2 then f (u t) else g (v t)
  have ea : EqOn h (f ∘ u) a := fun _ ht => ite_eq_left ht.2
  have eb : EqOn h (g ∘ v) b := by
    rintro t ⟨ht,_⟩
    rcases ht.eq_or_lt with e|e
    · subst t
      norm_num [h,u,v,f1,g0]
    · exact ite_eq_right (not_le.mpr e)
  have ca : ContinuousOn h a :=
    (cf.comp (show ContinuousOn u a by unfold u; fun_prop) mu).congr ea
  have cb : ContinuousOn h b :=
    (cg.comp (show ContinuousOn v b by unfold v; fun_prop) mv).congr eb
  have E : a ∪ b = timeSet := Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
  have ch : ContinuousOn h timeSet := E ▸ ca.union_of_isClosed cb isClosed_Icc isClosed_Icc
  have mh : MapsTo h timeSet P := by
    intro t ht
    rw [← E] at ht
    rcases ht with ht|ht
    · rw [ea ht]; exact mf (mu ht)
    · rw [eb ht]; exact mg (mv ht)
  refine iInf_le_of_le h (iInf_le_of_le
    ⟨ch,mh,by norm_num [h,u,f0],by norm_num [h,v,g1]⟩ ?_)
  have split : eVariationOn h a + eVariationOn h b = eVariationOn h timeSet := by
    simpa only [univ_inter] using eVariationOn.Icc_add_Icc h
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (1/2:ℝ) ≤ 1 by norm_num) (mem_univ _)
  rw [← split, eVariationOn.congr ea, eVariationOn.congr eb]
  exact add_le_add (eVariationOn.comp_le_of_monotoneOn f u
    (fun _ _ _ _ ht => mul_le_mul_of_nonneg_left ht (by norm_num)) mu)
    (eVariationOn.comp_le_of_monotoneOn g v
      (fun _ _ _ _ ht => sub_le_sub (mul_le_mul_of_nonneg_left ht (by norm_num)) le_rfl) mv)

#print axioms length_self
#print axioms length_symm
#print axioms length_triangle
end Piercing


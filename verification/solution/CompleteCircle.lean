import ArcSites
import OpenTwo
open Set Metric
open Piercing.Inside
open scoped RealInnerProductSpace
namespace Piercing.Simplified
theorem complete_circle {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
    {o : Plane} {ρ : ℝ} (hp : SimpleRegion P) (ho : o ∈ P) (pos : 0 < ρ)
    (ball : closedBall o (4*ρ) ⊆ P) (centers : ∀ i, c i ∈ P)
    (hr : ∀ i, 0 ≤ r i) (hm : ∀ i j, d P (c i) (c j) ≤ r i+r j)
    (deep : Deep P c r o ρ) : ∃ a : ℝ, 5/2*ρ ≤ a ∧ a ≤ 14/5*ρ ∧
    ∃ p : Fin 3 → Plane, (∀ j, dist o (p j) = a) ∧
      ∀ i, r i < d P o (c i) → ∃ j, p j ∈ geoDisk P (c i) (r i) := by
  obtain ⟨F,hF,_⟩ := radial_map hp ho
  let A : Room := ⟨P,o,ρ,F,hp,ho,pos,hF,ball⟩
  let I := {i | r i < d P o (c i)}
  by_cases ne : Nonempty (↥I)
  · have direction (i : ↥I) : ∃ u : Plane, ‖u‖ = 1 ∧ F (c i) = d P o (c i) • u := by
      have hn : c i ≠ o := by
        intro eq
        have a : r i < d P o (c i) := i.property
        rw [eq,d_self ho] at a
        exact a.not_ge (hr i)
      obtain ⟨v,hv⟩ := step_exists hp ho (centers i) hn
      exact ⟨_,norm_unit hv.ne,hF.along _ (centers i) _ hv⟩
    choose u hu dir using direction
    let T (i : ↥I) : Target A :=
      ⟨c i,r i,u i,(d P o (c i)-r i)/ρ,centers i,hr i,hu i,dir i,
        (deep i i.property).1,(deep i i.property).2.1,(div_mul_cancel₀ _ pos.ne').symm,
        (le_div_iff₀ pos).mp (by
          have h := (deep i i.property).2.2
          change min 4 (2.5*(1+(d P o (c i)-r i)/ρ)) ≤ d P o (c i)/ρ
          norm_num at h ⊢
          exact h)⟩
    obtain ⟨s,m,g,i,L,U,h⟩ := circle_sites T (fun i j => hm i j)
    let angle : Fin 3 → ℝ := ![-L,(U-L)/2,U]
    refine ⟨s*ρ,?_,?_,fun j => place A s (T i).u (angle j),?_,?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith only [g.lo]) pos.le
    · exact mul_le_mul_of_nonneg_right (by linarith only [g.hi]) pos.le
    · intro j
      change dist A.o (spot A s (rot (T i).u (angle j))) = s*A.ρ
      rw [spot,loc_smul,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,unit (T i).hu,
        mul_one,Real.norm_eq_abs,abs_of_pos (mul_pos (by linarith [g.lo]) A.pos)]
    intro k hk
    rcases h ⟨k,hk⟩ with b|b|b
    · exact ⟨0,b⟩
    · exact ⟨1,b⟩
    exact ⟨2,b⟩
  have he : ‖pt 1 0‖ = 1 := by
    have e := real_inner_self_eq_norm_sq (pt 1 0)
    rw [dot_xy] at e
    change (1:ℝ)*1+0*0 = _ at e
    nlinarith [norm_nonneg (pt 1 0)]
  refine ⟨5/2*ρ,le_rfl,by linarith,fun _ => o+(5/2*ρ) • pt 1 0,?_,?_⟩
  · intro j
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  exact fun i hi => (ne ⟨⟨i,hi⟩⟩).elim
#print axioms complete_circle
end Piercing.Simplified

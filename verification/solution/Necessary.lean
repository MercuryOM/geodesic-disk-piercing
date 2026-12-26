import MetricBridge
import Witness
open Set Piercing
open scoped ENNReal
namespace DCG

theorem need {k : ℕ} (b : Bound k) : 4 ≤ k := by
  classical
  obtain ⟨hp,valid,pairs,miss⟩ := square_witness
  let c : Fin 16 → square := fun i => ⟨(disks i).center,(valid i).1⟩
  let r : Fin 16 → ℝ := fun i => (disks i).r
  have hr (i) : 0 ≤ r i := (valid i).2.le
  have meet : ∀ i j, i ≠ j → (Ball square (c i) (r i) ∩ Ball square (c j) (r j)).Nonempty := by
    intro i j _
    obtain ⟨p,hp',hi,hj⟩ := pairs i j
    rw [ball_eq hp (c i).property (hr i),ball_eq hp (c j).property (hr j)]
    exact ⟨p,⟨hp',hi⟩,hp',hj⟩
  obtain ⟨S,card,hit⟩ := b square (region_iff.mpr hp) 16 c r hr meet
  by_contra small
  have le : S.card ≤ 3 := by omega
  let e := S.equivFin
  let f : Fin 3 → square := fun j =>
    if hj : j.val < S.card then (e.symm ⟨j.val,hj⟩).val else c 0
  obtain ⟨i,h⟩ := miss f
  obtain ⟨z,hz,hb⟩ := hit i
  rw [ball_eq hp (c i).property (hr i)] at hb
  let a : ↥S := ⟨z,hz⟩
  have eq : f ((e a).castLE le) = z := by
    dsimp only [f,Fin.val_castLE]
    rw [dite_eq_left (e a).isLt]
    exact congrArg Subtype.val (e.symm_apply_apply a)
  have bad := h ((e a).castLE le)
  rw [eq] at bad
  exact bad.not_ge hb.2
#print axioms need
end DCG


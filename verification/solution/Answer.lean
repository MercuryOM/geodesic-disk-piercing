import Necessary
import Mixed
open Set Piercing
namespace DCG

theorem enough {k : ℕ} (hk : 4 ≤ k) : Bound k := by
  classical
  intro P shape m c r hr meet
  have hp := region_iff.mp shape
  obtain ⟨cp,ne,cl,n,hn,g,fr,inj⟩ := region_iff.mp shape
  have h := Simplified.mixed_upper P cp ne cl hn g fr inj
    (fun i => (c i).val) r (fun i => (c i).property) hr
  obtain ⟨f,hf⟩ := h (by
    intro i j hij
    have pair := meet i j hij
    rw [ball_eq hp (c i).property (hr i),ball_eq hp (c j).property (hr j)] at pair
    obtain ⟨z,⟨hz,hi⟩,_,hj⟩ := pair
    exact ⟨z,hz,hi,hj⟩)
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans (by simpa using hk),?_⟩
  intro i
  obtain ⟨j,hj⟩ := hf i
  refine ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,?_⟩
  rw [ball_eq hp (c i).property (hr i)]
  exact ⟨(f j).property,hj⟩

theorem answer : Exact := fun _ => ⟨need,enough⟩
#print axioms enough
#print axioms answer
end DCG

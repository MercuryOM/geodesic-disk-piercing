import Data
namespace Piercing
set_option maxHeartbeats 4000000

theorem all_good : ∀ i, good (disks i) = true := by decide +kernel
theorem all_pairs : ∀ i j, closePair (disks i) (disks j) = true := by decide +kernel
def N : ℤ := 10^27
def sites : Fin 4 → ℤ × ℤ := ![(0,0),(3*N,0),(-15*(N/10),26*(N/10)),(-15*(N/10),-26*(N/10))]
theorem all_sites : ∀ i, ∃ j, atSite (disks i) (sites j).1 (sites j).2 = true := by
  decide +kernel

end Piercing

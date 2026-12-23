import CellSound
import CellData0
import CellData1
import CellData2
import CellData3
import CellData4
import CellData5
import CellData6
import CellData7
import CellData8
import CellData9
import CellData10
import CellData11
import CellData12
import CellData13
import CellData14
import CellData15
namespace Piercing

theorem scalar_closed : Right.ScalarOpen := by
  intro t h
  rcases h with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
  · exact Cells.sound Cells.stamp0 a
  · exact Cells.sound Cells.stamp1 a
  · exact Cells.sound Cells.stamp2 a
  · exact Cells.sound Cells.stamp3 a
  · exact Cells.sound Cells.stamp4 a
  · exact Cells.sound Cells.stamp5 a
  · exact Cells.sound Cells.stamp6 a
  · exact Cells.sound Cells.stamp7 a
  · exact Cells.sound Cells.stamp8 a
  · exact Cells.sound Cells.stamp9 a
  · exact Cells.sound Cells.stamp10 a
  · exact Cells.sound Cells.stamp11 a
  · exact Cells.sound Cells.stamp12 a
  · exact Cells.sound Cells.stamp13 a
  · exact Cells.sound Cells.stamp14 a
  · exact Cells.sound Cells.stamp15 a

/-- Four points suffice for every pairwise intersecting family of closed
    geodesic disks in a simple polygon, and no smaller universal bound works. -/
theorem exact_four : ExactFour := Right.exact_of_scalar scalar_closed

theorem upper_four : Bound 4 := exact_four.1

theorem sharp : Bound 4 ∧ ¬ Bound 3 := ⟨upper_four,not_three⟩

#print axioms scalar_closed
#print axioms exact_four
#print axioms upper_four
#print axioms sharp
end Piercing

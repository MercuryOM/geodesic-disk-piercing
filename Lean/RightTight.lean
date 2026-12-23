import RightBounds
namespace Piercing.Right
open Strip
set_option maxHeartbeats 12000000
theorem test0 : every Tight tree0 = true := by decide +kernel
theorem test1 : every Tight tree1 = true := by decide +kernel
theorem test2 : every Tight tree2 = true := by decide +kernel
theorem test3 : every Tight tree3 = true := by decide +kernel
theorem test4 : every Tight tree4 = true := by decide +kernel
theorem test5 : every Tight tree5 = true := by decide +kernel
theorem test6 : every Tight tree6 = true := by decide +kernel
theorem test7 : every Tight tree7 = true := by decide +kernel
theorem test8 : every Tight tree8 = true := by decide +kernel
theorem test9 : every Tight tree9 = true := by decide +kernel
theorem test10 : every Tight tree10 = true := by decide +kernel
theorem test11 : every Tight tree11 = true := by decide +kernel
theorem test12 : every Tight tree12 = true := by decide +kernel
theorem test13 : every Tight tree13 = true := by decide +kernel
theorem test14 : every Tight tree14 = true := by decide +kernel
theorem test15 : every Tight tree15 = true := by decide +kernel

theorem tight {t : Tile} (h : Catalog t) : Tight t = true := by
  rcases h with a|a|a|a|a|a|a|a|a|a|a|a|a|a|a|a
  · exact of_every test0 a
  · exact of_every test1 a
  · exact of_every test2 a
  · exact of_every test3 a
  · exact of_every test4 a
  · exact of_every test5 a
  · exact of_every test6 a
  · exact of_every test7 a
  · exact of_every test8 a
  · exact of_every test9 a
  · exact of_every test10 a
  · exact of_every test11 a
  · exact of_every test12 a
  · exact of_every test13 a
  · exact of_every test14 a
  · exact of_every test15 a

#print axioms tight
end Piercing.Right

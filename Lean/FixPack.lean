import FixBand
import Piece0
import Piece1
import Piece2
import Piece3
import Piece4
import Piece5
import Piece6
import Piece7
import Piece8
import Piece9
import Piece10
import Piece11
import Piece12
import Piece13
import Piece14
namespace Piercing.Fix

set_option maxHeartbeats 600000
def thin : Band := ⟨true,250000000000,258820000000,300000000000,522000000000,
  852945484776,3400000000000,860000000000⟩
def middle : Band := ⟨false,258819000000,294000000000,300000000000,500000000000,
  866025403784,3860000000000,698396000000⟩
def broad : Band := ⟨false,294000000000,333334000000,205000000000,500000000000,
  866025403784,3860000000000,832861000000⟩

theorem num0 : thin.valid row0 = true := by decide +kernel
theorem range0 : Range thin 860000000000 930000000000 :=
  @Piercing.Fix.single thin row0 verify0 num0

theorem num1 : thin.valid row1 = true := by decide +kernel
theorem range1 : Range thin 930000000000 965000000000 :=
  @Piercing.Fix.single thin row1 verify1 num1

theorem num2 : thin.valid row2 = true := by decide +kernel
theorem range2 : Range thin 965000000000 982500000000 :=
  @Piercing.Fix.single thin row2 verify2 num2

theorem num3 : thin.valid row3 = true := by decide +kernel
theorem range3 : Range thin 982500000000 991250000000 :=
  @Piercing.Fix.single thin row3 verify3 num3

theorem num4 : thin.valid row4 = true := by decide +kernel
theorem range4 : Range thin 991250000000 1000000000000 :=
  @Piercing.Fix.single thin row4 verify4 num4

theorem num5 : middle.valid row5 = true := by decide +kernel
theorem range5 : Range middle 698396000000 773797000000 :=
  @Piercing.Fix.single middle row5 verify5 num5

theorem num6 : middle.valid row6 = true := by decide +kernel
theorem range6 : Range middle 773797000000 849198000000 :=
  @Piercing.Fix.single middle row6 verify6 num6

theorem num7 : middle.valid row7 = true := by decide +kernel
theorem range7 : Range middle 849198000000 924599000000 :=
  @Piercing.Fix.single middle row7 verify7 num7

theorem num8 : middle.valid row8 = true := by decide +kernel
theorem range8 : Range middle 924599000000 962299000000 :=
  @Piercing.Fix.single middle row8 verify8 num8

theorem num9 : middle.valid row9 = true := by decide +kernel
theorem range9 : Range middle 962299000000 981149000000 :=
  @Piercing.Fix.single middle row9 verify9 num9

theorem num10 : middle.valid row10 = true := by decide +kernel
theorem range10 : Range middle 981149000000 1000000000000 :=
  @Piercing.Fix.single middle row10 verify10 num10

theorem num11 : broad.valid row11 = true := by decide +kernel
theorem range11 : Range broad 832861000000 916430000000 :=
  @Piercing.Fix.single broad row11 verify11 num11

theorem num12 : broad.valid row12 = true := by decide +kernel
theorem range12 : Range broad 916430000000 958215000000 :=
  @Piercing.Fix.single broad row12 verify12 num12

theorem num13 : broad.valid row13 = true := by decide +kernel
theorem range13 : Range broad 958215000000 979107000000 :=
  @Piercing.Fix.single broad row13 verify13 num13

theorem num14 : broad.valid row14 = true := by decide +kernel
theorem range14 : Range broad 979107000000 1000000000000 :=
  @Piercing.Fix.single broad row14 verify14 num14

theorem thin_ok : Range thin thin.start Grid.base :=
  (@Piercing.Fix.join thin 860000000000 930000000000 1000000000000 range0 
     (@Piercing.Fix.join thin 930000000000 965000000000 1000000000000 range1 
     (@Piercing.Fix.join thin 965000000000 982500000000 1000000000000 range2 
     (@Piercing.Fix.join thin 982500000000 991250000000 1000000000000 range3 
     range4))))
#print axioms thin_ok

theorem middle_ok : Range middle middle.start Grid.base :=
  (@Piercing.Fix.join middle 698396000000 773797000000 1000000000000 range5 
     (@Piercing.Fix.join middle 773797000000 849198000000 1000000000000 range6 
     (@Piercing.Fix.join middle 849198000000 924599000000 1000000000000 range7 
     (@Piercing.Fix.join middle 924599000000 962299000000 1000000000000 range8 
     (@Piercing.Fix.join middle 962299000000 981149000000 1000000000000 range9 
     range10)))))
#print axioms middle_ok

theorem broad_ok : Range broad broad.start Grid.base :=
  (@Piercing.Fix.join broad 832861000000 916430000000 1000000000000 range11 
     (@Piercing.Fix.join broad 916430000000 958215000000 1000000000000 range12 
     (@Piercing.Fix.join broad 958215000000 979107000000 1000000000000 range13 
     range14)))
#print axioms broad_ok

end Piercing.Fix

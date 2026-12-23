import LowFour
import LowData0
import LowData1
import LowData2
import LowData3
import LowData4
import LowData5
import LowData6
import LowData7
import LowData8
import LowData9
import LowData10
import LowData11
import LowData12
import LowData13
import LowData14
import LowData15
import LowData16
import LowData17
import LowData18
import LowData19
import LowData20
import LowData21
import LowData22
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Low
open Grid (base base_pos)
open Long (Gate edge)
open Fix (X Y)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h H σ q : ℝ} {F : Plane → Plane} {u v w a z x e n : Plane} {i j l : ι} {r : Row}

theorem join {b c k p t : ℤ} (a : Band b k p) (d : Band c p t) (g : b ≤ c) :
    Band c k t := by
  intro ι P C R o ρ B h F u v w x a' e i j s r l u'
  rcases le_total (M*h) (p:ℝ) with y|y
  · exact a s ((mul_le_mul_of_nonneg_right (by exact_mod_cast g)
      s.hard.supported.minimum.positive.le).trans r) l y
  exact d s r y u'

set_option maxHeartbeats 2000000

theorem step0 : Band 2150000000000 0 40000000000 :=
  @four row0 (by decide +kernel) verify0

theorem band0 : Band 2150000000000 0 40000000000 :=
  step0

theorem step1 : Band 2280000000000 40000000000 80000000000 :=
  @four row1 (by decide +kernel) verify1

theorem band1 : Band 2280000000000 0 80000000000 :=
  join band0 step1 (by decide)

theorem step2 : Band 2450000000000 80000000000 150000000000 :=
  @four row2 (by decide +kernel) verify2

theorem band2 : Band 2450000000000 0 150000000000 :=
  join band1 step2 (by decide)

theorem step3 : Band 2650000000000 150000000000 210000000000 :=
  @four row3 (by decide +kernel) verify3

theorem band3 : Band 2650000000000 0 210000000000 :=
  join band2 step3 (by decide)

theorem step4 : Band 2850000000000 210000000000 260000000000 :=
  @four row4 (by decide +kernel) verify4

theorem band4 : Band 2850000000000 0 260000000000 :=
  join band3 step4 (by decide)

theorem step5 : Band 3000000000000 260000000000 270000000000 :=
  @four row5 (by decide +kernel) verify5

theorem band5 : Band 3000000000000 0 270000000000 :=
  join band4 step5 (by decide)

theorem step6 : Band 3000000000000 270000000000 280000000000 :=
  @four row6 (by decide +kernel) verify6

theorem band6 : Band 3000000000000 0 280000000000 :=
  join band5 step6 (by decide)

theorem step7 : Band 3000000000000 280000000000 290000000000 :=
  @four row7 (by decide +kernel) verify7

theorem band7 : Band 3000000000000 0 290000000000 :=
  join band6 step7 (by decide)

theorem step8 : Band 3100000000000 290000000000 300000000000 :=
  @four row8 (by decide +kernel) verify8

theorem band8 : Band 3100000000000 0 300000000000 :=
  join band7 step8 (by decide)

theorem step9 : Band 3100000000000 300000000000 310000000000 :=
  @four row9 (by decide +kernel) verify9

theorem band9 : Band 3100000000000 0 310000000000 :=
  join band8 step9 (by decide)

theorem step10 : Band 3200000000000 310000000000 320000000000 :=
  @four row10 (by decide +kernel) verify10

theorem band10 : Band 3200000000000 0 320000000000 :=
  join band9 step10 (by decide)

theorem step11 : Band 3200000000000 320000000000 330000000000 :=
  @four row11 (by decide +kernel) verify11

theorem band11 : Band 3200000000000 0 330000000000 :=
  join band10 step11 (by decide)

theorem step12 : Band 3300000000000 330000000000 340000000000 :=
  @four row12 (by decide +kernel) verify12

theorem band12 : Band 3300000000000 0 340000000000 :=
  join band11 step12 (by decide)

theorem step13 : Band 3300000000000 340000000000 350000000000 :=
  @four row13 (by decide +kernel) verify13

theorem band13 : Band 3300000000000 0 350000000000 :=
  join band12 step13 (by decide)

theorem step14 : Band 3400000000000 350000000000 360000000000 :=
  @four row14 (by decide +kernel) verify14

theorem band14 : Band 3400000000000 0 360000000000 :=
  join band13 step14 (by decide)

theorem step15 : Band 3400000000000 360000000000 370000000000 :=
  @four row15 (by decide +kernel) verify15

theorem band15 : Band 3400000000000 0 370000000000 :=
  join band14 step15 (by decide)

theorem step16 : Band 3500000000000 370000000000 380000000000 :=
  @four row16 (by decide +kernel) verify16

theorem band16 : Band 3500000000000 0 380000000000 :=
  join band15 step16 (by decide)

theorem step17 : Band 3500000000000 380000000000 390000000000 :=
  @four row17 (by decide +kernel) verify17

theorem band17 : Band 3500000000000 0 390000000000 :=
  join band16 step17 (by decide)

theorem step18 : Band 3600000000000 390000000000 400000000000 :=
  @four row18 (by decide +kernel) verify18

theorem band18 : Band 3600000000000 0 400000000000 :=
  join band17 step18 (by decide)

theorem step19 : Band 3700000000000 400000000000 410000000000 :=
  @four row19 (by decide +kernel) verify19

theorem band19 : Band 3700000000000 0 410000000000 :=
  join band18 step19 (by decide)

theorem step20 : Band 3800000000000 410000000000 420000000000 :=
  @four row20 (by decide +kernel) verify20

theorem band20 : Band 3800000000000 0 420000000000 :=
  join band19 step20 (by decide)

theorem step21 : Band 3900000000000 420000000000 430000000000 :=
  @four row21 (by decide +kernel) verify21

theorem band21 : Band 3900000000000 0 430000000000 :=
  join band20 step21 (by decide)

theorem step22 : Band 3900000000000 430000000000 440000000000 :=
  @four row22 (by decide +kernel) verify22

theorem band22 : Band 3900000000000 0 440000000000 :=
  join band21 step22 (by decide)

def Stairs (ρ B h : ℝ) : Prop :=
  (2.15*ρ ≤ B → 0.04 < h) ∧
  (2.28*ρ ≤ B → 0.08 < h) ∧
  (2.45*ρ ≤ B → 0.15 < h) ∧
  (2.65*ρ ≤ B → 0.21 < h) ∧
  (2.85*ρ ≤ B → 0.26 < h) ∧
  (3*ρ ≤ B → 0.29 < h) ∧
  (3.1*ρ ≤ B → 0.31 < h) ∧
  (3.2*ρ ≤ B → 0.33 < h) ∧
  (3.3*ρ ≤ B → 0.35 < h) ∧
  (3.4*ρ ≤ B → 0.37 < h) ∧
  (3.5*ρ ≤ B → 0.39 < h) ∧
  (3.6*ρ ≤ B → 0.4 < h) ∧
  (3.7*ρ ≤ B → 0.41 < h) ∧
  (3.8*ρ ≤ B → 0.42 < h) ∧
  (3.9*ρ ≤ B → 0.44 < h)
theorem stairs (t : Tail P C R o ρ B F u v w j x i a h e)
    (bad : ¬ Pierces (fun l => geoDisk P (C l) (R l)) P 4) : Stairs ρ B h := by
  have g : 0 ≤ h := (abs_nonneg _).trans t.localRef.first
  have le : ((0:ℤ):ℝ) ≤ M*h := by push_cast;exact mul_nonneg base_pos.le g
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro d
    by_contra! a'
    exact bad (band0 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band1 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band2 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band3 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band4 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band7 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band9 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band11 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band13 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band15 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band17 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band18 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band19 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band20 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))
  · intro d
    by_contra! a'
    exact bad (band22 t (by norm_num [M,base];linarith only [d]) le
      (by norm_num [M,base];linarith only [a']))

#print axioms band22
#print axioms stairs
end Piercing.Low

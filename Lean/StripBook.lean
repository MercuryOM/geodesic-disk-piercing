import StripData0
import StripData1
import StripData2
import StripData3
import StripData4
import StripData5
import StripData6
import StripData7
import StripData8
import StripData9
import StripData10
import StripData11
import StripData12
import StripData13
import StripData14
import StripData15
open Set
open scoped RealInnerProductSpace
namespace Piercing.Strip

def Catalog (t : Tile) : Prop :=
  tree0.Has t ∨ tree1.Has t ∨ tree2.Has t ∨ tree3.Has t ∨ tree4.Has t ∨ tree5.Has t ∨ tree6.Has t ∨ tree7.Has t ∨ tree8.Has t ∨ tree9.Has t ∨ tree10.Has t ∨ tree11.Has t ∨ tree12.Has t ∨ tree13.Has t ∨ tree14.Has t ∨ tree15.Has t

def Selected (R C h : ℝ) : Prop := ∃ t, Catalog t ∧ Fits t R C h ∧ t.ok = true

variable {R C h : ℝ}
theorem choose {s : Tree} {a b H : ℤ} (v : s.check a b 0 scale H = true)
    (mem : ∀ t, s.Has t → Catalog t)
    (lo : 0 ≤ C) (hi : C ≤ 1)
    (ha : a ≤ M*R) (hb : M*R ≤ b) (hh : H ≤ M*h) : Selected R C h := by
  obtain ⟨t,h1,h2⟩ := Tree.locate v ha hb (by push_cast;exact mul_nonneg positive.le lo)
    (mul_le_of_le_one_right positive.le hi) hh
  exact ⟨t,mem t h1,h2⟩

set_option maxHeartbeats 5000000 in
theorem select (st : Low.Stairs 1 R h) (hp : 0 ≤ h) (lo : 0 ≤ C) (hi : C ≤ 1)
    (rl : 1.4 ≤ R) (rh : R ≤ 4) : Selected R C h := by
  unfold Low.Stairs at st
  simp only [mul_one] at st
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := st
  rcases le_total R 2.15 with b0|a1
  · apply choose check0 (fun _ e => Or.inl e) lo hi
    · norm_num [M,scale];linarith only [rl]
    · norm_num [M,scale];linarith only [b0]
    · norm_num [M,scale];linarith only [hp]
  rcases le_total R 2.28 with b1|a2
  · apply choose check1 (fun _ e => Or.inr (Or.inl e)) lo hi
    · norm_num [M,scale];linarith only [a1]
    · norm_num [M,scale];linarith only [b1]
    · norm_num [M,scale];linarith only [h1 a1]
  rcases le_total R 2.45 with b2|a3
  · apply choose check2 (fun _ e => Or.inr (Or.inr (Or.inl e))) lo hi
    · norm_num [M,scale];linarith only [a2]
    · norm_num [M,scale];linarith only [b2]
    · norm_num [M,scale];linarith only [h2 a2]
  rcases le_total R 2.65 with b3|a4
  · apply choose check3 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inl e)))) lo hi
    · norm_num [M,scale];linarith only [a3]
    · norm_num [M,scale];linarith only [b3]
    · norm_num [M,scale];linarith only [h3 a3]
  rcases le_total R 2.85 with b4|a5
  · apply choose check4 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))) lo hi
    · norm_num [M,scale];linarith only [a4]
    · norm_num [M,scale];linarith only [b4]
    · norm_num [M,scale];linarith only [h4 a4]
  rcases le_total R 3 with b5|a6
  · apply choose check5 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))) lo hi
    · norm_num [M,scale];linarith only [a5]
    · norm_num [M,scale];linarith only [b5]
    · norm_num [M,scale];linarith only [h5 a5]
  rcases le_total R 3.1 with b6|a7
  · apply choose check6 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))) lo hi
    · norm_num [M,scale];linarith only [a6]
    · norm_num [M,scale];linarith only [b6]
    · norm_num [M,scale];linarith only [h6 a6]
  rcases le_total R 3.2 with b7|a8
  · apply choose check7 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))) lo hi
    · norm_num [M,scale];linarith only [a7]
    · norm_num [M,scale];linarith only [b7]
    · norm_num [M,scale];linarith only [h7 a7]
  rcases le_total R 3.3 with b8|a9
  · apply choose check8 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))) lo hi
    · norm_num [M,scale];linarith only [a8]
    · norm_num [M,scale];linarith only [b8]
    · norm_num [M,scale];linarith only [h8 a8]
  rcases le_total R 3.4 with b9|a10
  · apply choose check9 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))))) lo hi
    · norm_num [M,scale];linarith only [a9]
    · norm_num [M,scale];linarith only [b9]
    · norm_num [M,scale];linarith only [h9 a9]
  rcases le_total R 3.5 with b10|a11
  · apply choose check10 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))))) lo hi
    · norm_num [M,scale];linarith only [a10]
    · norm_num [M,scale];linarith only [b10]
    · norm_num [M,scale];linarith only [h10 a10]
  rcases le_total R 3.6 with b11|a12
  · apply choose check11 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))))))) lo hi
    · norm_num [M,scale];linarith only [a11]
    · norm_num [M,scale];linarith only [b11]
    · norm_num [M,scale];linarith only [h11 a11]
  rcases le_total R 3.7 with b12|a13
  · apply choose check12 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))))))) lo hi
    · norm_num [M,scale];linarith only [a12]
    · norm_num [M,scale];linarith only [b12]
    · norm_num [M,scale];linarith only [h12 a12]
  rcases le_total R 3.8 with b13|a14
  · apply choose check13 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))))))))))) lo hi
    · norm_num [M,scale];linarith only [a13]
    · norm_num [M,scale];linarith only [b13]
    · norm_num [M,scale];linarith only [h13 a13]
  rcases le_total R 3.9 with b14|a15
  · apply choose check14 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e))))))))))))))) lo hi
    · norm_num [M,scale];linarith only [a14]
    · norm_num [M,scale];linarith only [b14]
    · norm_num [M,scale];linarith only [h14 a14]
  apply choose check15 (fun _ e => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (e)))))))))))))))) lo hi
  · norm_num [M,scale];linarith only [a15]
  · norm_num [M,scale];linarith only [rh]
  · norm_num [M,scale];linarith only [h15 a15]

#print axioms select
end Piercing.Strip



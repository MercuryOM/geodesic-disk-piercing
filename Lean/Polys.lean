import Branches
namespace Piercing.Inside
noncomputable section

def den (t z : ℝ) := 2.5 + (13/16)*t - 2*z
def num (z : ℝ) := 6.25 - z^2
def cap (t a : ℝ) := 0.09 + 0.605*t + 0.201*a
def testV (t z a : ℝ) := den t z*(z+a)-num z*(cap t a)^2/2
def testT (t z a : ℝ) := (num z-2.5*den t z)*(z+a)-1.5*num z*(cap t a)^2/2 -
  (num z-4*den t z)*2.5*cap t a

set_option maxHeartbeats 3000000

theorem testV0 {t z : ℝ} (ht : 0 ≤ t) (_hz : 5/16 ≤ z) (hle : t ≤ z) (hu : z ≤ 1) :
    0 < testV t z 0 := by
  let x := 1-z
  let y := t
  let w := z-t
  have hx : 0 ≤ x := sub_nonneg.mpr hu
  have hy : 0 ≤ y := ht
  have hw : 0 ≤ w := sub_nonneg.mpr hle
  have he : 0 ≤ z-5/16 := sub_nonneg.mpr _hz
  have e : testV t z 0 = 1/1000 +
      (38219/80000)*w^4 +
      (195007/80000)*y*w^3 +
      (1115367/320000)*y^2*w^2 +
      (251077/160000)*y^3*w +
      (13939/320000)*y^4 +
      (68057/20000)*x*w^3 +
      (173873/16000)*x*y*w^2 +
      (1478067/160000)*x*y^2*w +
      (283793/160000)*x*y^3 +
      (213847/40000)*x^2*w^2 +
      (838713/80000)*x^2*y*w +
      (1278051/320000)*x^2*y^2 +
      (18663/8000)*x^3*w +
      (31881/16000)*x^3*y +
      (29/16000)*x^4 +
      0.09*(z-5/16)*x^3 := by
    unfold testV num den cap x y w
    ring
  rw [e]
  positivity

theorem testV1 {t z : ℝ} (ht : 0 ≤ t) (_hz : 5/16 ≤ z) (hle : t ≤ z) (hu : z ≤ 1) :
    0 < testV t z 1 := by
  let x := 1-z
  let y := t
  let w := z-t
  have hx : 0 ≤ x := sub_nonneg.mpr hu
  have hy : 0 ≤ y := ht
  have hw : 0 ≤ w := sub_nonneg.mpr hle
  have he : 0 ≤ z-5/16 := sub_nonneg.mpr _hz
  have e : testV t z 1 = 1/1000 +
      (6213699/8000000)*w^4 +
      (15230243/4000000)*y*w^3 +
      (46412739/8000000)*y^2*w^2 +
      (410919/125000)*y^3*w +
      (8072/15625)*y^4 +
      (13044337/2000000)*x*w^3 +
      (82016117/4000000)*x*y*w^2 +
      (76615587/4000000)*x*y^2*w +
      (1293009/250000)*x*y^3 +
      (51794287/4000000)*x^2*w^2 +
      (103384449/4000000)*x^2*y*w +
      (94029699/8000000)*x^2*y^2 +
      (750049/80000)*x^3*w +
      (1454043/160000)*x^3*y +
      (723999/320000)*x^4 +
      0.09*(z-5/16)*x^3 := by
    unfold testV num den cap x y w
    ring
  rw [e]
  positivity

theorem testT0 {t z : ℝ} (ht : 0 ≤ t) (_hz : 5/16 ≤ z) (hle : t ≤ z) (hu : z ≤ 1) :
    0 < testT t z 0 := by
  let x := 1-z
  let y := t
  let w := z-t
  have hx : 0 ≤ x := sub_nonneg.mpr hu
  have hy : 0 ≤ y := ht
  have hw : 0 ≤ w := sub_nonneg.mpr hle
  
  have e : testT t z 0 = 1/1000 +
      (517737/160000)*w^5 +
      (762789/80000)*y*w^4 +
      (1184677/128000)*y^2*w^3 +
      (1865763/640000)*y^3*w^2 +
      (15879/640000)*y^4*w +
      (42137/640000)*y^5 +
      (1682741/160000)*x*w^4 +
      (21147/800)*x*y*w^3 +
      (16686483/640000)*x*y^2*w^2 +
      (4772011/320000)*x*y^3*w +
      (121767/25600)*x*y^4 +
      (955283/80000)*x^2*w^3 +
      (1215179/40000)*x^2*y*w^2 +
      (22102711/640000)*x^2*y^2*w +
      (10302111/640000)*x^2*y^3 +
      (486311/80000)*x^3*w^2 +
      (431943/20000)*x^3*y*w +
      (11979613/640000)*x^3*y^2 +
      (14233/6400)*x^4*w +
      (25973/3200)*x^4*y +
      (25753/32000)*x^5 := by
    unfold testT num den cap x y w
    ring
  rw [e]
  positivity

theorem testT1 {t z : ℝ} (ht : 0 ≤ t) (_hz : 5/16 ≤ z) (hle : t ≤ z) (hu : z ≤ 1) :
    0 < testT t z 1 := by
  let x := 1-z
  let y := t
  let w := z-t
  have hx : 0 ≤ x := sub_nonneg.mpr hu
  have hy : 0 ≤ y := ht
  have hw : 0 ≤ w := sub_nonneg.mpr hle
  
  have e : testT t z 1 = 1/1000 +
      (84819097/16000000)*w^5 +
      (59218511/3200000)*y*w^4 +
      (15670787/640000)*y^2*w^3 +
      (49388933/3200000)*y^3*w^2 +
      (123211/25000)*y^4*w +
      (193853/250000)*y^5 +
      (331903141/16000000)*x*w^4 +
      (246212551/4000000)*x*y*w^3 +
      (1121118441/16000000)*x*y^2*w^2 +
      (307649417/8000000)*x*y^3*w +
      (4597733/500000)*x*y^4 +
      (254038883/8000000)*x^2*w^3 +
      (646194559/8000000)*x^2*y*w^2 +
      (1214139313/16000000)*x^2*y^2*w +
      (429827961/16000000)*x^2*y^3 +
      (198502711/8000000)*x^3*w^2 +
      (211649461/4000000)*x^3*y*w +
      (500790547/16000000)*x^3*y^2 +
      (1386357/128000)*x^4*w +
      (1943731/128000)*x^4*y +
      (1491317/640000)*x^5 := by
    unfold testT num den cap x y w
    ring
  rw [e]
  positivity
end
end Piercing.Inside

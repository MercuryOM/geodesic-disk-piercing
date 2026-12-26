import NearSpec
import Quarter
open Set
noncomputable section
namespace Piercing.Simplified
abbrev Four := Fin 4 → ℝ × ℝ

def edgeSq (p : Four) (x y : ℝ) (i : Fin 4) := pow2 (p i).1 (p i).2 x y

def Tied (p : Four) (x y : ℝ) (i j : Fin 4) :=
  edgeSq p x y i = edgeSq p x y j ∧ ∀ k, edgeSq p x y i ≤ edgeSq p x y k

def AllEdges (R : Profile) (p : Four) :=
  ∀ x y i j, i ≠ j → Tied p x y i j →
    ∃ k, edgeSq p x y i = edgeSq p x y k ∧ R.Cover (p k).1 (p k).2 x y

def Side (R : Profile) (p : Four) (i j a b : Fin 4) :=
  R.PairOK (p i).1 (p i).2 (p j).1 (p j).2 (p a).1 (p a).2 (p b).1 (p b).2

theorem six {R : Profile} {p : Four}
    (s01 : Side R p 0 1 2 3) (s02 : Side R p 0 2 1 3) (s30 : Side R p 3 0 1 2)
    (s12 : Side R p 1 2 0 3) (s13 : Side R p 1 3 0 2) (s23 : Side R p 2 3 0 1) :
    AllEdges R p := by
  intro x y i j ne hit
  have go {i j a b : Fin 4} (s : Side R p i j a b) (h : Tied p x y i j) :
      ∃ k, edgeSq p x y i = edgeSq p x y k ∧ R.Cover (p k).1 (p k).2 x y :=
    ⟨i,rfl,s x y h.1 (h.2 a) (h.2 b)⟩
  have back {i j a b : Fin 4} (s : Side R p j i a b) (h : Tied p x y i j) :
      ∃ k, edgeSq p x y i = edgeSq p x y k ∧ R.Cover (p k).1 (p k).2 x y :=
    ⟨j,h.1,s x y h.1.symm (h.1.symm.trans_le (h.2 a)) (h.1.symm.trans_le (h.2 b))⟩
  fin_cases i <;> fin_cases j
  · exact (ne rfl).elim
  · exact go s01 hit
  · exact go s02 hit
  · exact back s30 hit
  · exact back s01 hit
  · exact (ne rfl).elim
  · exact go s12 hit
  · exact go s13 hit
  · exact back s02 hit
  · exact back s12 hit
  · exact (ne rfl).elim
  · exact go s23 hit
  · exact go s30 hit
  · exact back s13 hit
  · exact back s23 hit
  exact (ne rfl).elim

/-- Real coordinates in the oriented local frame. The two final thresholds
    are conservative upper roundings for the X and Y normal constraints. -/
structure Layout where
  R : Profile
  p : Four
  B : ℝ
  upperX : ℝ
  upperY : ℝ

def signCoord (neg : Bool) (x : ℝ) := if neg then -x else x
def signedX (neg : Bool) (t : ℝ) := signCoord neg (X t)
def signedY (neg : Bool) (t : ℝ) := signCoord neg (Y t)

namespace Layout
variable (s : Layout)
def b0 := (s.R.T-1.733*s.R.H)/2
def coeff (neg : Bool) : ℝ := if neg then 0.916 else 0.917
def bK (neg : Bool) : ℝ := if neg then 1/3 else 1/4

def Allowed (neg down : Bool) (t L : ℝ) : Prop :=
  let x := signedX neg t
  let y := signedY down t
  if s.R.tri then
    L = max (1/16) (max (-bK neg*x) ((coeff neg*x+0.4*Y t)/6.3))
  else L = 1/s.B ∨ (s.R.ext = true ∧ (
    (x ≤ -s.R.H ∧ L = max (1/max s.B (15/4)) ((-s.R.H*x+s.upperX*Y t)/s.B)) ∨
    (s.R.strong = false ∧ down = true ∧
      ((L = max (1/max s.B (15/4)) ((s.b0*y+s.upperY*X t)/s.B)) ∨
      (neg = true ∧ s.R.H ≤ s.B*(1/max s.B (15/4)) ∧ L = 1/max s.B (15/4))))))

def Loss (neg down : Bool) (t z : ℝ) :=
  z = 1 ∨ (neg = true ∧ z =
    s.R.A*(1+ (if s.R.tri then 0.956*signedX neg t+
        (if down then 0 else 0.292*signedY down t) else signedX neg t)))

def At (neg down : Bool) (t : ℝ) :=
  ∃ i : Fin 4, ∃ z L : ℝ, s.Allowed neg down t L ∧ s.Loss neg down t z ∧
    Test ((s.p i).1*signedX neg t+(s.p i).2*signedY down t) z L
      ((s.p i).1^2+(s.p i).2^2)

def DirectionsOK := ∀ neg down t, 0 ≤ t → t ≤ 1 → s.At neg down t

theorem join {neg down : Bool} {t : ℝ} {p : Patch} (i : Fin 4)
    (h : p.OK t) (hl : s.Allowed neg down t (p.lam t)) (hs : s.Loss neg down t (p.loss t))
    (hx : p.px = signCoord neg (s.p i).1) (hy : p.py = signCoord down (s.p i).2) :
    s.At neg down t := by
  refine ⟨i,p.loss t,p.lam t,hl,hs,?_⟩
  unfold Patch.OK Patch.sq Patch.dot at h
  rw [hx,hy] at h
  cases neg <;> cases down <;> simpa [signedX,signedY,signCoord] using h
end Layout

#print axioms six
#print axioms Layout.join
end Piercing.Simplified

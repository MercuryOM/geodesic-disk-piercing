import CapWide
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Cap

def Tri (m : Plane) (ρ k c t r : ℝ) : Set Plane :=
  {x | ⟪(-k) • m,x⟫ ≤ ρ ∧ ⟪vec m t (-c),x⟫ ≤ r*ρ ∧ ⟪vec m t c,x⟫ ≤ r*ρ}

def Safe (P : Set Plane) (o m : Plane) (ρ k c t r : ℝ) :=
  ∀ x ∈ Tri m ρ k c t r, o+x ∈ P

variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B k y c t r : ℝ} {F : Plane → Plane} {u v w m : Plane}

theorem contains (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (h : Shape k c t r) (hm : ‖m‖ = 1)
    (eu : u = vec m (-k) (Real.sqrt (1-k^2)))
    (ev : v = vec m (-k) (-Real.sqrt (1-k^2))) :
    Safe P o m ρ k c t r := by
  obtain ⟨y,A,X,hy,p,cost⟩ := h.build
  rw [← hy] at eu ev
  have H := s.minimum.directions s.radial
  let e := vec m A (-X)
  let f := vec m A X
  obtain ⟨a,b,dv,du,de⟩ := p.shields hm (H.units _ s.first) (H.units _ s.second)
    s.surrounds.1 eu ev (e := e) (f := f) rfl rfl
  rintro x ⟨hl,hr,hs⟩
  apply s.triangle fail a b dv du de h.low (by linarith [h.high])
  · have eq : u+v = (2:ℝ) • ((-k) • m) := by rw [eu,ev];unfold vec;module
    rw [eq,real_inner_smul_left]
    linarith only [hl]
  · have g := p.cost eu ev (-1)
    rw [neg_one_mul,neg_one_mul] at g
    change ⟪(2*c) • vec m A (-X) + u + v,x⟫ ≤ _
    rw [g,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hr p.xp.le,
      mul_le_mul_of_nonneg_right cost s.minimum.positive.le]
  · have g := p.cost eu ev 1
    rw [one_mul,one_mul,add_right_comm] at g
    change ⟪(2*c) • vec m A X + v + u,x⟫ ≤ _
    rw [g,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hs p.xp.le,
      mul_le_mul_of_nonneg_right cost s.minimum.positive.le]

theorem safe_of_shape (s : Supported P C R o ρ B F u v w)
    (fail : ¬ GapPoint P C R o F u v) (h : Shape (gapK u v) c t r) :
    Safe P o (midRay u v) ρ (gapK u v) c t r := by
  have H := s.minimum.directions s.radial
  obtain ⟨hm,eu,ev⟩ := axes (H.units _ s.first) (H.units _ s.second) s.surrounds.1 h.hi
  exact contains s fail h hm eu ev

theorem tri_convex (m : Plane) (ρ k c t r : ℝ) : Convex ℝ (Tri m ρ k c t r) := by
  rintro x ⟨a,b,d⟩ y ⟨e,f,g⟩ i j hi hj ij
  have h {q : Plane} {l : ℝ} (hx : ⟪q,x⟫ ≤ l) (hy : ⟪q,y⟫ ≤ l) :
      ⟪q,i • x+j • y⟫ ≤ l := by
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left hx hi,mul_le_mul_of_nonneg_left hy hj,
      congrArg (fun a => a*l) ij]
  exact ⟨h a e,h b f,h d g⟩

theorem Safe.see {x z : Plane} (h : Safe P o m ρ k c t r)
    (hx : x ∈ Tri m ρ k c t r) (hz : z ∈ Tri m ρ k c t r) :
    Visible P (o+x) (o+z) := by
  intro a ha
  rw [show linePt (o+x) (o+z) a = o+((1-a) • x + a • z) by unfold linePt;module]
  exact h _ (tri_convex m ρ k c t r hx hz (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel 1 a))

#print axioms safe_of_shape
#print axioms tri_convex
end Piercing.Cap

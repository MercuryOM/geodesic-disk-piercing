import Chart
import Transfer
import Assemble
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
namespace Chart
variable (C : Chart) {R : Layout} {f : Plane → ℝ} {K : Set Plane} {o : Plane}

def LabelBound (C : Chart) (R : Layout) (f : Plane → ℝ) :=
  ∀ p q x y, R.R.Cover p q x y → C.ρ*len (x-p) (y-q) ≤ f (C.loc x y)

theorem edges (tab : AllEdges R.R R.p) (bound : C.LabelBound R f) :
    Edges (C.sites R.p) f := by
  intro v i j ne near eq
  obtain ⟨x,y,rfl⟩ := C.onto v
  have tie : Tied R.p x y i j := by
    constructor
    · apply mul_left_cancel₀ (pow_ne_zero 2 C.pos.ne')
      rw [← C.distance,← C.distance,eq]
    intro k
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos C.pos)
    rw [← C.distance,← C.distance]
    exact pow_le_pow_left₀ dist_nonneg (near k) 2
  obtain ⟨k,_,h⟩ := tab x y i j ne tie
  apply (near k).trans
  rw [sites,loc_dist]
  exact bound _ _ _ _ h

def CutBound (C : Chart) (R : Layout) (o : Plane) (K : Set Plane) :=
  ∀ (u : Plane) (n b : Bool) (t z L : ℝ), ‖u‖ = 1 → 0 ≤ t → t ≤ 1 →
  C.Xc u = signedX n t → C.Yc u = signedY b t →
  R.Allowed n b t L → R.Loss n b t z →
    ∃ D : ℝ, 0 < D ∧ D ≤ 16 ∧ z ≤ D ∧ L = 1/D ∧ o+(C.ρ*D) • u ∈ K

def LossBound (C : Chart) (R : Layout) (f : Plane → ℝ) :=
  ∀ (u : Plane) (n b : Bool) (t z : ℝ), ‖u‖ = 1 → 0 ≤ t → t ≤ 1 →
  C.Xc u = signedX n t → C.Yc u = signedY b t → R.Loss n b t z →
    ∀ d : ℝ, 0 ≤ d → d-C.ρ*z ≤ f (d • u)

theorem rays (tab : R.DirectionsOK) (cuts : C.CutBound R o K) (loss : C.LossBound R f) :
    Rays K o (C.sites R.p) f (16*C.ρ) := by
  intro u hu
  obtain ⟨n,b,t,ht,le,hx,hy⟩ := C.directions u hu
  obtain ⟨i,z,L,hl,hz,test⟩ := tab n b t ht le
  obtain ⟨D,dp,db,dz,eq,cut⟩ := cuts u n b t z L hu ht le hx hy hl hz
  refine ⟨C.ρ*D,C.ρ*z,i,mul_pos C.pos dp,?_,cut,?_,?_⟩
  · rw [mul_comm];exact mul_le_mul_of_nonneg_right db C.pos.le
  · let p := C.chart (R.p i).1 (R.p i).2
    have h : Test ⟪p,u⟫ z (1/D) (‖p‖^2) := by
      unfold p
      rw [C.dot,C.norm,(C.coord _ _).1,(C.coord _ _).2,hx,hy,← eq]
      exact test
    have g := test_chord hu dp dz h
    rw [mul_smul,sites,loc,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos C.pos,← dist_eq_norm,← mul_sub]
    exact mul_le_mul_of_nonneg_left g C.pos.le
  intro a ha
  exact loss u n b t z hu ht le hx hy hz a ((mul_pos C.pos dp).le.trans ha)

theorem plan {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ} {F : Plane → Plane}
    (near : AllEdges R.R R.p) (far : R.DirectionsOK)
    (labels : C.LabelBound R f) (cuts : C.CutBound R o K) (loss : C.LossBound R f)
    (cv : Convex ℝ K) (ho : o ∈ interior K) (sub : K ⊆ P)
    (inside : ∀ i, o+C.sites R.p i ∈ K)
    (nonneg : ∀ x, 0 ≤ f x) (lip : ∀ x y, f y ≤ f x+dist y x)
    (lower : ∀ i, f (F (c i)) ≤ r i) : HasPlan P c r o C.ρ F :=
  ⟨K,C.sites R.p,f,⟨cv,ho,sub,inside,by have := C.pos;positivity,nonneg,lip,
    C.edges near labels,C.rays far cuts loss⟩,lower⟩

#print axioms plan
end Chart
end Piercing.Simplified

import RightSelect
import RightFar
namespace Piercing.Right
open Prune (Miss Constraint Angular Path)
variable {ρ R C S X Y d z U V l c f h Z A t D r k L : ℝ}

def Near (R C S h l c f Z A : ℝ) : Prop :=
  ∃ t d z U V X Y k L : ℝ,
    Angular 1 l c Z A t d z U ∧ z ≤ 1 ∧ d ≤ R ∧
    1+z ≤ d*(1-h) ∧ 1+z ≤ d*(1-|X|) ∧
    0 ≤ V ∧ U^2+V^2 = 1 ∧ X = c*U-f*V ∧ Y = f*U+c*V ∧
    Path R C S X Y d k z 1 L ∧ ∀ D, Long.Test 1 l A Z D → d-z < D

def Far (R l c Z A : ℝ) : Prop :=
  (∃ t z U, Angular 1 l c Z A t R z U) ∧ ∀ D, Long.Test 1 l A Z D → R < D

def Counter (R C S h l c f : ℝ) : Prop :=
  ∀ Z A, R ≤ Z → Z*(c*C+f*S) ≤ A → Near R C S h l c f Z A ∨ Far R l c Z A

theorem scale_test (hp : 0 < ρ) (g : Long.Test 1 l A Z D) :
    Long.Test ρ (l*ρ) (A*ρ) (Z*ρ) (D*ρ) := by
  obtain ⟨a,b,c,d,e⟩ := g
  refine ⟨mul_pos a hp,?_,?_,?_,?_⟩
  · linarith only [mul_nonneg b hp.le]
  · linarith only [mul_le_mul_of_nonneg_right c (sq_nonneg ρ)]
  · linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg ρ)]
  rcases e with h|h
  · left;linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ρ)]
  right;linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ρ^4 by positivity)]

theorem scale_ang (hp : 0 < ρ) (g : Angular ρ (l*ρ) c (Z*ρ) (A*ρ) t d z U) :
    Angular 1 l c Z A (t/ρ) (d/ρ) (z/ρ) U := by
  obtain ⟨⟨tp,lt,zp,le,n,miss⟩,⟨a,b⟩,⟨e,f⟩⟩ := g
  have eq : Real.sqrt (Z^2+(t/ρ)^2-2*(t/ρ)*A) =
      Real.sqrt ((Z*ρ)^2+t^2-2*t*(A*ρ))/ρ := by
    rw [show Z^2+(t/ρ)^2-2*(t/ρ)*A = ((Z*ρ)^2+t^2-2*t*(A*ρ))/ρ^2 by field_simp,
      Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq hp.le]
  refine ⟨⟨div_pos tp hp,(div_lt_iff₀ hp).mpr lt,div_pos zp hp,div_le_div_of_nonneg_right le hp.le,
    n,?_⟩,⟨?_,?_⟩,?_⟩
  · field_simp;linarith only [miss]
  · field_simp;linarith only [a]
  · field_simp;linarith only [b]
  rw [eq]
  generalize Real.sqrt ((Z*ρ)^2+t^2-2*t*(A*ρ)) = w at e f ⊢
  constructor
  · field_simp;linarith only [e]
  field_simp;linarith only [f]

theorem scale_path (hp : 0 < ρ) (p : Path (R*ρ) C S X Y d k z ρ L) :
    Path R C S X Y (d/ρ) (k/ρ) (z/ρ) 1 (L/ρ) := by
  refine ⟨p.unit,p.ray,p.sin,p.cos,div_nonneg p.start hp.le,(div_le_iff₀ hp).mpr p.stop,
    div_nonneg p.length hp.le,?_,?_⟩
  · field_simp;linarith only [p.dist]
  field_simp;linarith only [p.cost]

theorem vertical_false (g : Counter R C S h l 0 f) (up : Strip.Upright R C S l)
    (st : Low.Stairs 1 R h) : False := by
  rcases g R (R*(0*C+f*S)) le_rfl le_rfl with n|n
  · obtain ⟨t,d,z,U,_,_,_,_,_,⟨m,b,_⟩,_,_,rate,_⟩ := n
    rw [zero_mul,sub_zero] at b
    rw [← mul_one l] at m b
    apply Prune.upright_false one_pos up m b
    intro big
    have a : 0.42 < h := st.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by linarith)
    linarith only [rate,m.pos,mul_lt_mul_of_pos_left a (m.pos.trans_le m.le)]
  obtain ⟨⟨t,z,U,m,b,_⟩,_⟩ := n
  rw [zero_mul,sub_zero] at b
  rw [← mul_one l] at m b
  exact Prune.upright_false one_pos up m b (fun g => by linarith)

#print axioms scale_ang
#print axioms vertical_false
end Piercing.Right


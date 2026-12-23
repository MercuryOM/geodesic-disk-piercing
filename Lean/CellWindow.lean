import CellRemote
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}
variable {i j a b v w q g : ℤ}


structure Window (i j v w : ℤ) (U V : ℝ) : Prop where
  ip : 0 ≤ un i
  lo : un i ≤ U
  hi : U ≤ un j
  vp : 0 ≤ un v
  vl : un v ≤ V
  vh : V ≤ un w

theorem window (s : Local t p R C S h l c f d z U V X Y)
    (lo : un i ≤ U) (hi : U ≤ un j) (b : roots i j v w = true) : Window i j v w U V := by
  have e : 0 ≤ (i:ℝ) ∧ (j:ℝ) ≤ M ∧ 0 ≤ (v:ℝ) ∧ 0 ≤ (w:ℝ) ∧
      (v:ℝ)^2+(j:ℝ)^2 ≤ M^2 ∧ M^2 ≤ (w:ℝ)^2+(i:ℝ)^2 := by
    unfold roots at b;unfold M;exact_mod_cast of_decide_eq_true b
  obtain ⟨a,_,x,y,k,g⟩ := e
  have mp := positive
  have p0 := show 0 ≤ un i from div_nonneg a mp.le
  have m : un v^2+un j^2 ≤ 1 := by unfold un;field_simp;linarith only [k]
  have n : 1 ≤ un w^2+un i^2 := by unfold un;field_simp;linarith only [g]
  refine ⟨p0,lo,hi,div_nonneg x mp.le,le_of_sq_le_sq ?_ s.vp0,
    le_of_sq_le_sq ?_ (div_nonneg y mp.le)⟩
  · linarith only [s.circle,m,pow_le_pow_left₀ s.upos hi 2]
  linarith only [s.circle,n,pow_le_pow_left₀ p0 lo 2]

noncomputable def xHi (p : Row) (j v : ℤ) := un p.c*un j-un p.v*un v
noncomputable def yHi (p : Row) (j w : ℤ) := un p.f*un j+un p.c*un w

theorem coords (s : Local t p R C S h l c f d z U V X Y) (r : Window i j v w U V) :
    un p.u*un i-un p.f*un w ≤ X ∧ X ≤ xHi p j v ∧
    un p.v*un i+un p.u*un v ≤ Y ∧ Y ≤ yHi p j w := by
  have a := mul_le_mul s.c0 r.lo r.ip s.east
  have a' := mul_le_mul s.f0 r.lo r.ip s.north.le
  have b := mul_le_mul s.c1 r.hi s.upos (s.east.trans s.c1)
  have b' := mul_le_mul s.f1 r.hi s.upos (s.north.le.trans s.f1)
  have x := mul_le_mul s.c0 r.vl r.vp s.east
  have x' := mul_le_mul s.f0 r.vl r.vp s.north.le
  have y := mul_le_mul s.c1 r.vh s.vp0 (s.east.trans s.c1)
  have y' := mul_le_mul s.f1 r.vh s.vp0 (s.north.le.trans s.f1)
  rw [s.xx,s.yy]
  exact ⟨sub_le_sub a y',sub_le_sub b x',add_le_add a' x,add_le_add b' y⟩

theorem basic (s : Local t p R C S h l c f d z U V X Y)
    (r : Window i j v w U V) (g : rate t p i j v w b = true) : 1+z ≤ d*un b := by
  have l : (b:ℝ) ≤ M ∧ (M-t.h ≤ (b:ℝ) ∨
      M^2-((p.u:ℝ)*i-(p.f:ℝ)*w) ≤ M*b ∨ M^2+((p.c:ℝ)*j-(p.v:ℝ)*v) ≤ M*b) := by
    unfold rate at g;unfold M;exact_mod_cast of_decide_eq_true g
  have mp := positive
  obtain ⟨a,e,_⟩ := coords s r
  rcases l.2 with k|k|k
  · have h1 : 1-un t.h ≤ un b := by unfold un;field_simp;linarith only [k]
    exact s.ratio.trans (mul_le_mul_of_nonneg_left (by linarith only [h1,s.hl]) s.dp.le)
  · have h1 : 1-(un p.u*un i-un p.f*un w) ≤ un b := by unfold un;field_simp;linarith only [k]
    exact s.abs.trans (mul_le_mul_of_nonneg_left (by linarith only [h1,a,le_abs_self X]) s.dp.le)
  have h1 : 1+xHi p j v ≤ un b := by unfold xHi un;field_simp;linarith only [k]
  exact s.abs.trans (mul_le_mul_of_nonneg_left (by linarith only [h1,e,neg_le_abs X]) s.dp.le)

#print axioms basic
end Piercing.Cells

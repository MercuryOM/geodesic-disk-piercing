import PruneEdge
import PruneStop
open Set
open scoped RealInnerProductSpace
namespace Piercing.Prune

def Angular (ρ s c Z A t d z U : ℝ) : Prop :=
  Miss s t d z U ∧ Constraint s t z U (ρ-c*t) ∧
    Constraint s t z U (ρ+Real.sqrt (Z^2+t^2-2*t*A)-Z)

variable {P : Set Plane} {o a b u v j e q n m : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {ρ B r s t l Z A c σ : ℝ}

theorem limit_of_last {ι : Type} {C : ι → Plane} {R : ι → ℝ}
    {w x y : Plane} {i k : ι} {h : ℝ}
    (p : Last P C R o ρ B F u v w i x k y h j r s t) : Limit P o j B ρ := by
  apply closure_mono _ p.limiting
  rintro z ⟨a,b,c,_⟩
  exact ⟨a,b,c⟩

theorem left (G : Sweep P o a b u v r s F f) (cl : Clearance P o ρ B)
    (hp : 0 < ρ) (hr : 0 ≤ r) (hz : d P o a-r ≤ ρ) (hs : d P o b-s = ρ)
    (hd : det2 u v ≠ 0) (he : ‖e‖ = 1) (hf : InFan u v e)
    (hj : ‖j‖ = 1) (fan : Between e v j) (cut : Limit P o j B ρ)
    (hl : 0 < l) (hb : l ≤ B) (hn : ‖n‖ ≤ 1)
    (ng : ρ/l ≤ ⟪n,e⟫) (ok : B*⟪n+v,j⟫ ≤ 2*ρ)
    (hpos : 0 < d P o a-r) (hc : ⟪v,e⟫ ≤ c) (cx : c*l ≤ ρ)
    (zb : B ≤ Z) (top : Z*⟪e,j⟫ ≤ A)
    (miss : o+l • e ∉ geoDisk P a r) :
    ∃ t q, Passage P o q e t ∧ d P a q+d P b q = d P a b ∧ Stop e v j B t (d P b q-d P o b) ∧
      ((d P o a ≤ B ∧ Angular ρ l c Z A t (d P o a) (d P o a-r) ⟪e,unitDir o a⟫ ∧
        ∀ D, Long.Test ρ l A Z D → r < D) ∨
      (∃ z U, d P o a-r ≤ z ∧ Angular ρ l c Z A t B z U ∧ ¬ Long.Test ρ l A Z B)) := by
  obtain ⟨q,hq,t,ht,hv,eq,heq⟩ := G.closed_crossing hd he hf
  have h : Passage P o q e t := ⟨hq,he,ht,hv,eq⟩
  have g := limit_stop G h heq (hl.trans_le hb) fan cut
  have tl : t < l := by
    by_contra! y
    apply miss
    apply large_crossing_hit G.region G.left G.base hq hv eq (add_sub_cancel_left o (l • e))
      hl y hr (show d P o a-r = d P a o-r by rw [d_symm])
    have h1 := sub_nonneg.mpr ((one_le_div hl).mpr y)
    have hh : ρ*(t/l-1) = ρ/l*t-ρ := by ring
    linarith only [hh,mul_le_mul_of_nonneg_right hz h1,G.meet,hs,heq,
      g.project ht.le hn ng ok hp]
  have lin : d P a q ≤ r-(ρ-c*t) := by
    have y := G.radial.project G.region G.base G.right hq G.unitV G.dirV
    rw [h.image G.radial,real_inner_smul_right] at y
    linarith only [y,hs,G.meet,heq,mul_le_mul_of_nonneg_right hc ht.le]
  have pos : 0 ≤ ρ-c*t := by
    rcases le_total 0 c with w|w
    · linarith only [cx,mul_le_mul_of_nonneg_left tl.le w]
    linarith only [hp,mul_nonpos_of_nonpos_of_nonneg w ht.le]
  let y := Real.sqrt (Z^2+t^2-2*t*A)
  have rad : d P a q ≤ r-(ρ+y-Z) := by
    unfold y
    linarith only [g.radical he hj G.unitV ht.le zb top,G.meet,hs,heq]
  obtain ⟨p,_,z,zp,alt,w,out,cons⟩ := witness G.region cl G.base G.left hpos hr h tl.le hb pos lin miss
  have test {D : ℝ} (k : Long.Test ρ l A Z D) :
      0 ≤ ρ+y-Z ∧ t*(l-t) ≤ (ρ+y-Z)*(2*D-(ρ+y-Z)) := by
    have lo : 0 ≤ Z^2+t^2-2*t*A := by linarith only [k.2.2.2.1,sq_nonneg (t-A)]
    exact k.value ht.le tl.le (Real.sqrt_nonneg _) (Real.sq_sqrt lo)
  have ang : Angular ρ l c Z A t (dist o p) z ⟪e,unitDir o p⟫ := ⟨w,cons _ lin,cons _ rad⟩
  refine ⟨t,q,h,heq,g,?_⟩
  rcases alt with ⟨rfl,rfl,bp,ea⟩|bp
  · left
    rw [← ea] at ang out bp
    refine ⟨bp,ang,?_⟩
    intro D k
    by_contra! dr
    obtain ⟨py,val⟩ := test k
    have neg := out _ py rad
    rw [sub_sub_cancel] at neg
    exact neg.not_ge (Long.quad_near ht tl.le hr (by linarith only [hpos])
      (by linarith only [val,mul_le_mul_of_nonneg_left dr py]))
  rw [bp] at ang out
  refine .inr ⟨z,_,zp,ang,?_⟩
  intro k
  obtain ⟨py,val⟩ := test k
  have linear := (cons _ rad).2.trans (mul_le_of_le_one_right ht.le (abs_le.mp w.unit).2)
  exact (out _ py rad).not_ge (Long.quad_far ht tl.le hb py (by linarith only [zp,hpos])
    (by linarith only [linear]) val)

#print axioms left
end Piercing.Prune


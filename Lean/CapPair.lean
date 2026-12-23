import Axes
import TriFill
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Cap

structure Pair (k y c t A X : ℝ) : Prop where
  kp : 0 < k
  yp : 0 < y
  ap : 0 < A
  xp : 0 < X
  tp : 0 < t
  low : 1/2 ≤ c
  high : c ≤ 1
  ce : k*A+y*X = c
  te : y*A-k*X = t
  side : c*A-k = t*X
  norm : A^2+X^2 = 1
  far : y*X-k*A ≤ 2*c-1
  cross : 2*c*X ≤ y

variable {k y c t A X σ : ℝ} {m u v e f : Plane}

theorem Pair.reflect (p : Pair k y c t A X)
    (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hf : InFan u v (-e))
    (near : ⟪u,e⟫ = -c) (far : ⟪v,e⟫ = y*X-k*A)
    (ee : ⟪e,f⟫ = A^2-X^2) (ef : ⟪u,f⟫ = y*X-k*A) :
    Shield u v e f ((2*c) • e + u) c := by
  refine ⟨he,hf,near,far.trans_le p.far,?_,?_,?_⟩
  · have h := norm_add_sq_real ((2*c) • e) u
    rw [Grid.norm_axis he,hu,real_inner_smul_left,real_inner_comm u e,near] at h
    nlinarith only [h]
  · rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he,near]
    linarith
  rw [inner_add_left,real_inner_smul_left,ee,ef]
  linarith only [p.ce,mul_le_mul_of_nonneg_left p.cross p.xp.le,
    congrArg (fun a => 2*c*a) p.norm]

theorem Pair.shields (p : Pair k y c t A X) (hm : ‖m‖ = 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hd : 0 < det2 u v)
    (eu : u = vec m (-k) y) (ev : v = vec m (-k) (-y))
    (ee : e = vec m A (-X)) (ef : f = vec m A X) :
    Shield u v e f ((2*c) • e + u) c ∧ Shield v u f e ((2*c) • f + v) c ∧
    0 < det2 v e ∧ 0 < det2 f u ∧ 0 < det2 e f := by
  have hp := mul_pos p.kp p.xp
  have hq := mul_pos p.yp p.ap
  have dv : 0 < det2 v e := by rw [ev,ee,det hm];linarith
  have du : 0 < det2 f u := by rw [ef,eu,det hm];linarith
  have de : 0 < det2 e f := by rw [ee,ef,det hm];linarith only [mul_pos p.ap p.xp]
  have fe : InFan u v (-e) := by
    rw [fan_iff hd,dnegR,dnegL,← det_flip v e]
    refine ⟨?_,dv.le⟩
    rw [eu,ee,det hm];linarith only [p.te,p.tp]
  have ff : InFan u v (-f) := by
    rw [fan_iff hd,dnegR,dnegL,← det_flip f u]
    refine ⟨du.le,?_⟩
    rw [ef,ev,det hm];linarith only [p.te,p.tp]
  have h : ⟪e,f⟫ = A^2-X^2 := by rw [ee,ef,dot hm];ring
  have h1 : ⟪u,f⟫ = y*X-k*A := by rw [eu,ef,dot hm];ring
  have h2 : ⟪v,e⟫ = y*X-k*A := by rw [ev,ee,dot hm];ring
  refine ⟨p.reflect hu ?_ fe ?_ h2 h h1,p.reflect hv ?_ ff.swap ?_ h1
    ((real_inner_comm e f).trans h) h2,dv,du,de⟩
  · rw [ee];exact unit hm (by rw [neg_sq];exact p.norm)
  · rw [eu,ee,dot hm];linarith only [p.ce]
  · rw [ef];exact unit hm p.norm
  · rw [ev,ef,dot hm];linarith only [p.ce]

theorem Pair.cost (p : Pair k y c t A X) (eu : u = vec m (-k) y)
    (ev : v = vec m (-k) (-y)) (s : ℝ) :
    (2*c) • vec m A (s*X) + u + v = (2*X) • vec m t (s*c) := by
  rw [eu,ev]
  unfold vec
  have h : 2*c*A - 2*k = 2*X*t := by linarith only [p.side]
  calc
    _ = (2*c*A - 2*k) • m + (2*X*(s*c)) • Grid.turn m := by module
    _ = _ := by rw [h];module

end Piercing.Cap

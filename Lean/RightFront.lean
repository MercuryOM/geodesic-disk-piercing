import RightTurn
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
variable {R C S x y c f h k X Y A D a b z d s : ℝ}

theorem cover (n : a^2+b^2 = 1) (j : C^2+S^2 = 1) (u : X^2+Y^2 = 1)
    (cp : 0 ≤ C) (sp : 0 < S) (bp : 0 ≤ b) (lo : C ≤ a) (hi : X ≤ C)
    (dp : 0 ≤ d) (dd : 0 ≤ D) (dr : D ≤ R) (ds : D*(1-C) ≤ 2)
    (zp : 0 < z) (zh : z ≤ 1) (g : 1+z ≤ d*(1-X)) :
    z*D*(1-(a*C+b*S)) ≤ min R d*(1-(a*X+b*Y)) := by
  have c1 : 0 < 1-C := by nlinarith only [j,sp]
  have qr := ratio n j u cp sp bp lo hi
  have diff : 0 ≤ 1-(a*C+b*S) := sub_nonneg.mpr (scalar n j)
  rcases le_total R d with l|l
  · rw [min_eq_left l]
    have delta : 1-(a*C+b*S) ≤ 1-(a*X+b*Y) := by
      apply le_of_mul_le_mul_left _ c1
      linarith only [qr,mul_le_mul_of_nonneg_right hi diff]
    exact mul_le_mul ((mul_le_of_le_one_left dd zh).trans dr) delta diff (dd.trans dr)
  rw [min_eq_right l]
  apply le_of_mul_le_mul_left _ c1
  have e : z*D*(1-C) ≤ d*(1-X) := by linarith only [mul_le_mul_of_nonneg_left ds zp.le,zh,g]
  linarith only [mul_le_mul_of_nonneg_right e diff,mul_le_mul_of_nonneg_left qr dp]

theorem Aim.front (aim : Aim R C S (s*c) (s*f)) (j : C^2+S^2 = 1)
    (cp : 0 ≤ C) (sp : 0 ≤ S) (angle : c*S ≤ f*C)
    (e : c^2+f^2 = 1) (pc : 0 ≤ c) (pf : 0 < f) (ps : 0 < s)
    (n : a^2+b^2 = 1) (g : c < c*a+f*b) (t : c*Y ≤ f*X)
    (u : X^2+Y^2 = 1) (hi : X ≤ C) (dp : 0 ≤ d)
    (zp : 0 < z) (zh : z ≤ 1) (rate : 1+z ≤ d*(1-X)) :
    z ≤ s*(c*a+f*b)+min R d*(1-(a*X+b*Y)) := by
  obtain ⟨D,dd,dr,ds,front,_⟩ := aim
  obtain ⟨A,L,p,ap,lp,sg,id,le⟩ := fold e pc pf n g t
  have diff := sub_nonneg.mpr (scalar n u)
  have low := le_min (dd.trans dr) dp
  rcases le_or_gt z (s*(c*a+f*b)) with l|l
  · exact l.trans (le_add_of_nonneg_right (mul_nonneg low diff))
  have pj : 1 ≤ s*(c*C+f*S) := by
    have q := front C S j sp cp
    linarith only [q,congrArg (fun z => D*z) j]
  have aj := order p j lp sp sg angle (lt_of_mul_lt_mul_left
    (show s*(c*A+f*L) < s*(c*C+f*S) by rw [id];exact l.trans_le (zh.trans pj)) ps.le)
  have pos : 0 < S := by nlinarith only [p,j,aj,sp,cp,sq_nonneg L]
  have bound := cover p j u cp pos lp.le aj.le hi dp dd dr ds zp zh rate
  have h := front A L p lp.le ap
  have h0 : 0 ≤ s*(c*A+f*L) := by rw [id];exact mul_nonneg ps.le (pc.trans g.le)
  rw [← id]
  linarith only [bound,mul_le_mul_of_nonneg_left h zp.le,
    mul_le_of_le_one_left h0 zh,mul_le_mul_of_nonneg_left le low]

#print axioms Aim.front
end Piercing.Right

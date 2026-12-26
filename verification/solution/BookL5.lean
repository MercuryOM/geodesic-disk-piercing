import ArcRoot
import NearL5
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL5 : Layout := ⟨rowL5,![((39/100),(187/100)),((29/20),(-7/100)),((7/20),(-49/25)),((-23/50),(9/100))],(625/176),(Arc.root (2059/2500)),(Arc.root (9919772151/10000000000))⟩
theorem edgesL5 : AllEdges bookL5.R bookL5.p := by
  apply six
  · norm_num [Side,bookL5];exact nearL5_01
  · norm_num [Side,bookL5];exact nearL5_02
  · norm_num [Side,bookL5];exact nearL5_30
  · norm_num [Side,bookL5];exact nearL5_12
  · norm_num [Side,bookL5];exact nearL5_13
  · norm_num [Side,bookL5];exact nearL5_23

def clipL5RU0 : Patch := ⟨(29/20),(-7/100),1,0,0,(176/625),0,0,0,0⟩
theorem seamL5RU : ∃ t, Arc.Seam clipL5RU0 (5868119/2000000) (4000931/2000000) (15423/50000) (30847/100000) t ∧
    Tied bookL5.p (5868119/2000000) (4000931/2000000) 1 0 := by
  have c : Arc.CutOK clipL5RU0 (5868119/2000000) (4000931/2000000) (15423/50000) (30847/100000) (110973/31250) := by
    norm_num [Arc.CutOK,clipL5RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL5RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL5,Fin.forall_fin_succ]⟩
#print axioms seamL5RU
theorem certifyL5RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (30847/100000)) : clipL5RU0.OK t := by
  apply Arc.certified clipL5RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL5RU0

def clipL5RU1 : Patch := ⟨(39/100),(187/100),1,0,0,(176/625),0,0,0,0⟩
theorem certifyL5RU1 (t : ℝ) (l : (15423/50000) ≤ t) (h : t ≤ 1) : clipL5RU1.OK t := by
  apply Arc.certified clipL5RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL5RU1

theorem joinL5RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL5.At false false t := by
  obtain ⟨z,s,_⟩ := seamL5RU
  rcases le_total t z with uz|lz
  · refine bookL5.join 1 (certifyL5RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL5, rowL5, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5RU0, bookL5, rowL5,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL5RU0,bookL5,rowL5,signedX,signedY,signCoord]
    · norm_num [clipL5RU0,bookL5,signCoord]
    · norm_num [clipL5RU0,bookL5,signCoord]
  refine bookL5.join 0 (certifyL5RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL5, rowL5, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5RU1, bookL5, rowL5,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL5RU1,bookL5,rowL5,signedX,signedY,signCoord]
  · norm_num [clipL5RU1,bookL5,signCoord]
  · norm_num [clipL5RU1,bookL5,signCoord]

def clipL5RD0 : Patch := ⟨(29/20),(7/100),1,0,0,(176/625),0,0,0,0⟩
theorem seamL5RD : ∃ t, Arc.Seam clipL5RD0 (283360797/100000000) (21403803/10000000) (33523/100000) (8381/25000) t ∧
    Tied bookL5.p (283360797/100000000) (-21403803/10000000) 1 2 := by
  have c : Arc.CutOK clipL5RD0 (283360797/100000000) (21403803/10000000) (33523/100000) (8381/25000) (710227/200000) := by
    norm_num [Arc.CutOK,clipL5RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL5RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL5,Fin.forall_fin_succ]⟩
#print axioms seamL5RD
theorem certifyL5RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (8381/25000)) : clipL5RD0.OK t := by
  apply Arc.certified clipL5RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL5RD0

def clipL5RD1 : Patch := ⟨(7/20),(49/25),1,0,0,(176/625),0,0,0,0⟩
theorem certifyL5RD1 (t : ℝ) (l : (33523/100000) ≤ t) (h : t ≤ 1) : clipL5RD1.OK t := by
  apply Arc.certified clipL5RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL5RD1

theorem joinL5RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL5.At false true t := by
  obtain ⟨z,s,_⟩ := seamL5RD
  rcases le_total t z with uz|lz
  · refine bookL5.join 1 (certifyL5RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL5, rowL5, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5RD0, bookL5, rowL5,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL5RD0,bookL5,rowL5,signedX,signedY,signCoord]
    · norm_num [clipL5RD0,bookL5,signCoord]
    · norm_num [clipL5RD0,bookL5,signCoord]
  refine bookL5.join 2 (certifyL5RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL5, rowL5, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5RD1, bookL5, rowL5,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL5RD1,bookL5,rowL5,signedX,signedY,signCoord]
  · norm_num [clipL5RD1,bookL5,signCoord]
  · norm_num [clipL5RD1,bookL5,signCoord]

def clipL5LU0 : Patch := ⟨(23/50),(9/100),(50/29),(-50/29),0,(4/15),(1848/15625),((Arc.root (2059/2500))/(625/176)),0,0⟩
theorem seamL5LU : ∃ t, Arc.Seam clipL5LU0 (291721783/100000000) (94253599/40000000) (17671/50000) (35343/100000) t ∧
    Tied bookL5.p (-291721783/100000000) (94253599/40000000) 3 0 := by
  have c : Arc.CutOK clipL5LU0 (291721783/100000000) (94253599/40000000) (17671/50000) (35343/100000) (3749999/1000000) := by
    have zr : Arc.root (2059/2500) ≤ (36301/40000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL5LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL5,Fin.forall_fin_succ]⟩
#print axioms seamL5LU
theorem certifyL5LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (35343/100000)) : clipL5LU0.OK t := by
  have zr : Arc.root (2059/2500) ≤ (36301/40000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (2059/2500) ^2=(2059/2500) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL5LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL5LU0 (L:=(4/15))
    · norm_num [clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL5LU0 (L:=(4/15))
    · norm_num [clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL5LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL5LU0

def clipL5LU1 : Patch := ⟨(-39/100),(187/100),(50/29),(-50/29),0,(4/15),(1848/15625),((Arc.root (2059/2500))/(625/176)),0,0⟩
theorem certifyL5LU1 (t : ℝ) (l : (17671/50000) ≤ t) (h : t ≤ (63911/100000)) : clipL5LU1.OK t := by
  have zr : Arc.root (2059/2500) ≤ (36301/40000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (2059/2500) ^2=(2059/2500) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL5LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL5LU1 (L:=(4/15))
    · norm_num [clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL5LU1 (L:=(61972360419992/220072123765625))
    · norm_num [clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL5LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL5LU1

def clipL5LU2 : Patch := ⟨(-39/100),(187/100),1,0,0,(176/625),0,0,0,0⟩
theorem certifyL5LU2 (t : ℝ) (l : (6391/10000) ≤ t) (h : t ≤ 1) : clipL5LU2.OK t := by
  apply Arc.certified clipL5LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL5LU2

theorem joinL5LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL5.At true false t := by
  obtain ⟨z,s,_⟩ := seamL5LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL5LU1 (a:=(6391/10000)) (b:=(63911/100000)) (by norm_num)
    (by norm_num [clipL5LU1,Patch.loss,X,Y]) (by norm_num [clipL5LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL5.join 3 (certifyL5LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL5, rowL5, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL5LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5LU0, bookL5, rowL5]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL5LU0,bookL5,rowL5,signedX,signedY,signCoord]
      ring
    · norm_num [clipL5LU0,bookL5,signCoord]
    · norm_num [clipL5LU0,bookL5,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL5.join 0 (certifyL5LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL5, rowL5, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL5LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5LU1, bookL5, rowL5]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL5LU1,bookL5,rowL5,signedX,signedY,signCoord]
      ring
    · norm_num [clipL5LU1,bookL5,signCoord]
    · norm_num [clipL5LU1,bookL5,signCoord]
  refine bookL5.join 0 (certifyL5LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL5, rowL5, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5LU2, bookL5, rowL5,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL5LU2,bookL5,rowL5,signedX,signedY,signCoord]
  · norm_num [clipL5LU2,bookL5,signCoord]
  · norm_num [clipL5LU2,bookL5,signCoord]

def clipL5LD0 : Patch := ⟨(23/50),(-9/100),(50/29),(-50/29),0,(4/15),(1848/15625),((Arc.root (2059/2500))/(625/176)),0,0⟩
theorem seamL5LD : ∃ t, Arc.Seam clipL5LD0 (61697221/20000000) (213216461/100000000) (6239/20000) (7799/25000) t ∧
    Tied bookL5.p (-61697221/20000000) (-213216461/100000000) 3 2 := by
  have c : Arc.CutOK clipL5LD0 (61697221/20000000) (213216461/100000000) (6239/20000) (7799/25000) (3749999/1000000) := by
    have zr : Arc.root (2059/2500) ≤ (36301/40000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL5LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL5,Fin.forall_fin_succ]⟩
#print axioms seamL5LD
theorem certifyL5LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (7799/25000)) : clipL5LD0.OK t := by
  have zr : Arc.root (2059/2500) ≤ (36301/40000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (2059/2500) ^2=(2059/2500) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL5LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL5LD0 (L:=(4/15))
    · norm_num [clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL5LD0 (L:=(4/15))
    · norm_num [clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL5LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL5LD0

def clipL5LD1 : Patch := ⟨(-7/20),(49/25),(50/29),(-50/29),0,(4/15),(1848/15625),((Arc.root (2059/2500))/(625/176)),0,0⟩
theorem certifyL5LD1 (t : ℝ) (l : (6239/20000) ≤ t) (h : t ≤ (63911/100000)) : clipL5LD1.OK t := by
  have zr : Arc.root (2059/2500) ≤ (36301/40000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (2059/2500) ^2=(2059/2500) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL5LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL5LD1 (L:=(4/15))
    · norm_num [clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL5LD1 (L:=(61972360419992/220072123765625))
    · norm_num [clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL5LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL5LD1

def clipL5LD2 : Patch := ⟨(-7/20),(49/25),1,0,0,(176/625),0,0,0,0⟩
theorem certifyL5LD2 (t : ℝ) (l : (6391/10000) ≤ t) (h : t ≤ 1) : clipL5LD2.OK t := by
  apply Arc.certified clipL5LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL5LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL5LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL5LD2

theorem joinL5LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL5.At true true t := by
  obtain ⟨z,s,_⟩ := seamL5LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL5LD1 (a:=(6391/10000)) (b:=(63911/100000)) (by norm_num)
    (by norm_num [clipL5LD1,Patch.loss,X,Y]) (by norm_num [clipL5LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL5.join 3 (certifyL5LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL5, rowL5, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL5LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5LD0, bookL5, rowL5]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL5LD0,bookL5,rowL5,signedX,signedY,signCoord]
      ring
    · norm_num [clipL5LD0,bookL5,signCoord]
    · norm_num [clipL5LD0,bookL5,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL5.join 2 (certifyL5LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL5, rowL5, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL5LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5LD1, bookL5, rowL5]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL5LD1,bookL5,rowL5,signedX,signedY,signCoord]
      ring
    · norm_num [clipL5LD1,bookL5,signCoord]
    · norm_num [clipL5LD1,bookL5,signCoord]
  refine bookL5.join 2 (certifyL5LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL5, rowL5, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL5LD2, bookL5, rowL5,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL5LD2,bookL5,rowL5,signedX,signedY,signCoord]
  · norm_num [clipL5LD2,bookL5,signCoord]
  · norm_num [clipL5LD2,bookL5,signCoord]
theorem raysL5 : bookL5.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL5RU t lo hi
  · exact joinL5RD t lo hi
  · exact joinL5LU t lo hi
  exact joinL5LD t lo hi
#print axioms raysL5
end
end Piercing.Simplified

import ArcRoot
import NearL2
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL2 : Layout := ⟨rowL2,![((11/25),(93/50)),((151/100),(1/25)),((13/25),(-189/100)),((-11/25),(-1/50))],(125/44),(Arc.root (9271/10000)),(Arc.root (37558750719/40000000000))⟩
theorem edgesL2 : AllEdges bookL2.R bookL2.p := by
  apply six
  · norm_num [Side,bookL2];exact nearL2_01
  · norm_num [Side,bookL2];exact nearL2_02
  · norm_num [Side,bookL2];exact nearL2_30
  · norm_num [Side,bookL2];exact nearL2_12
  · norm_num [Side,bookL2];exact nearL2_13
  · norm_num [Side,bookL2];exact nearL2_23

def clipL2RU0 : Patch := ⟨(151/100),(1/25),1,0,0,(44/125),0,0,0,0⟩
theorem seamL2RU : ∃ t, Arc.Seam clipL2RU0 (113417239/50000000) (171037303/100000000) (1339/4000) (8369/25000) t ∧
    Tied bookL2.p (113417239/50000000) (171037303/100000000) 1 0 := by
  have c : Arc.CutOK clipL2RU0 (113417239/50000000) (171037303/100000000) (1339/4000) (8369/25000) (710227/250000) := by
    norm_num [Arc.CutOK,clipL2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL2RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL2,Fin.forall_fin_succ]⟩
#print axioms seamL2RU
theorem certifyL2RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (8369/25000)) : clipL2RU0.OK t := by
  apply Arc.certified clipL2RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL2RU0

def clipL2RU1 : Patch := ⟨(11/25),(93/50),1,0,0,(44/125),0,0,0,0⟩
theorem certifyL2RU1 (t : ℝ) (l : (1339/4000) ≤ t) (h : t ≤ 1) : clipL2RU1.OK t := by
  apply Arc.certified clipL2RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL2RU1

theorem joinL2RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL2.At false false t := by
  obtain ⟨z,s,_⟩ := seamL2RU
  rcases le_total t z with uz|lz
  · refine bookL2.join 1 (certifyL2RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL2, rowL2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2RU0, bookL2, rowL2,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL2RU0,bookL2,rowL2,signedX,signedY,signCoord]
    · norm_num [clipL2RU0,bookL2,signCoord]
    · norm_num [clipL2RU0,bookL2,signCoord]
  refine bookL2.join 0 (certifyL2RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL2, rowL2, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2RU1, bookL2, rowL2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL2RU1,bookL2,rowL2,signedX,signedY,signCoord]
  · norm_num [clipL2RU1,bookL2,signCoord]
  · norm_num [clipL2RU1,bookL2,signCoord]

def clipL2RD0 : Patch := ⟨(151/100),(-1/25),1,0,0,(4/15),((Arc.root (37558750719/40000000000))/(125/44)),(-543499/6250000),0,0⟩
theorem seamL2RD : ∃ t, Arc.Seam clipL2RD0 (315703559/100000000) (202376437/100000000) (293/1000) (29301/100000) t ∧
    Tied bookL2.p (315703559/100000000) (-202376437/100000000) 1 2 := by
  have c : Arc.CutOK clipL2RD0 (315703559/100000000) (202376437/100000000) (293/1000) (29301/100000) (3749999/1000000) := by
    have zr : Arc.root (37558750719/40000000000) ≤ (193801/200000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL2RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL2,Fin.forall_fin_succ]⟩
#print axioms seamL2RD
theorem certifyL2RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (29301/100000)) : clipL2RD0.OK t := by
  have zr : Arc.root (37558750719/40000000000) ≤ (193801/200000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (37558750719/40000000000) ^2=(37558750719/40000000000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL2RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL2RD0 (L:=(2131811/6250000))
    · norm_num [clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL2RD0 (L:=(4/15))
    · norm_num [clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL2RD0

def clipL2RD1 : Patch := ⟨(13/25),(189/100),1,0,0,(4/15),((Arc.root (37558750719/40000000000))/(125/44)),(-543499/6250000),0,0⟩
theorem certifyL2RD1 (t : ℝ) (l : (293/1000) ≤ t) (h : t ≤ 1) : clipL2RD1.OK t := by
  have zr : Arc.root (37558750719/40000000000) ≤ (193801/200000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (37558750719/40000000000) ^2=(37558750719/40000000000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL2RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL2RD1 (L:=(4/15))
    · norm_num [clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL2RD1 (L:=(4/15))
    · norm_num [clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL2RD1

theorem joinL2RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL2.At false true t := by
  obtain ⟨z,s,_⟩ := seamL2RD
  rcases le_total t z with uz|lz
  · refine bookL2.join 1 (certifyL2RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inl ?_⟩⟩
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2RD0, bookL2, rowL2]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · left;norm_num [Layout.Loss,Patch.loss,clipL2RD0,bookL2,rowL2,signedX,signedY,signCoord]
    · norm_num [clipL2RD0,bookL2,signCoord]
    · norm_num [clipL2RD0,bookL2,signCoord]
  refine bookL2.join 2 (certifyL2RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
    refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inl ?_⟩⟩
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2RD1, bookL2, rowL2]
      rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
      ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipL2RD1,bookL2,rowL2,signedX,signedY,signCoord]
  · norm_num [clipL2RD1,bookL2,signCoord]
  · norm_num [clipL2RD1,bookL2,signCoord]

def clipL2LU0 : Patch := ⟨(11/25),(-1/50),(100/73),(-100/73),0,(4/15),(297/3125),((Arc.root (9271/10000))/(125/44)),0,0⟩
theorem seamL2LU : ∃ t, Arc.Seam clipL2LU0 (135637159/50000000) (54744867/25000000) (8831/25000) (1413/4000) t ∧
    Tied bookL2.p (-135637159/50000000) (54744867/25000000) 3 0 := by
  have c : Arc.CutOK clipL2LU0 (135637159/50000000) (54744867/25000000) (8831/25000) (1413/4000) (871571/250000) := by
    have zr : Arc.root (9271/10000) ≤ (962861/1000000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL2LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL2,Fin.forall_fin_succ]⟩
#print axioms seamL2LU
theorem certifyL2LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (1413/4000)) : clipL2LU0.OK t := by
  have zr : Arc.root (9271/10000) ≤ (962861/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9271/10000) ^2=(9271/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL2LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL2LU0 (L:=(4/15))
    · norm_num [clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL2LU0 (L:=(80658089127/281196390625))
    · norm_num [clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL2LU0

def clipL2LU1 : Patch := ⟨(-11/25),(93/50),(100/73),(-100/73),0,(4/15),(297/3125),((Arc.root (9271/10000))/(125/44)),0,0⟩
theorem certifyL2LU1 (t : ℝ) (l : (8831/25000) ≤ t) (h : t ≤ (9477/12500)) : clipL2LU1.OK t := by
  have zr : Arc.root (9271/10000) ≤ (962861/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9271/10000) ^2=(9271/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL2LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL2LU1 (L:=(630129393388/2196833003125))
    · norm_num [clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL2LU1 (L:=(541340117109/1537897056250))
    · norm_num [clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL2LU1

def clipL2LU2 : Patch := ⟨(-11/25),(93/50),1,0,0,(44/125),0,0,0,0⟩
theorem certifyL2LU2 (t : ℝ) (l : (15163/20000) ≤ t) (h : t ≤ 1) : clipL2LU2.OK t := by
  apply Arc.certified clipL2LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL2LU2

theorem joinL2LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL2.At true false t := by
  obtain ⟨z,s,_⟩ := seamL2LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL2LU1 (a:=(15163/20000)) (b:=(9477/12500)) (by norm_num)
    (by norm_num [clipL2LU1,Patch.loss,X,Y]) (by norm_num [clipL2LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL2.join 3 (certifyL2LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL2LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2LU0, bookL2, rowL2]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL2LU0,bookL2,rowL2,signedX,signedY,signCoord]
      ring
    · norm_num [clipL2LU0,bookL2,signCoord]
    · norm_num [clipL2LU0,bookL2,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL2.join 0 (certifyL2LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL2LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2LU1, bookL2, rowL2]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL2LU1,bookL2,rowL2,signedX,signedY,signCoord]
      ring
    · norm_num [clipL2LU1,bookL2,signCoord]
    · norm_num [clipL2LU1,bookL2,signCoord]
  refine bookL2.join 0 (certifyL2LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL2, rowL2, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2LU2, bookL2, rowL2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL2LU2,bookL2,rowL2,signedX,signedY,signCoord]
  · norm_num [clipL2LU2,bookL2,signCoord]
  · norm_num [clipL2LU2,bookL2,signCoord]

def clipL2LD0 : Patch := ⟨(11/25),(1/50),(100/73),(-100/73),0,(4/15),0,0,0,0⟩
theorem seamL2LD : ∃ t, Arc.Seam clipL2LD0 (569830561/200000000) (15238759/6250000) (36947/100000) (9237/25000) t ∧
    Tied bookL2.p (-569830561/200000000) (-15238759/6250000) 3 2 := by
  have c : Arc.CutOK clipL2LD0 (569830561/200000000) (15238759/6250000) (36947/100000) (9237/25000) (3749999/1000000) := by
    norm_num [Arc.CutOK,clipL2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL2LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL2,Fin.forall_fin_succ]⟩
#print axioms seamL2LD
theorem certifyL2LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (9237/25000)) : clipL2LD0.OK t := by
  apply Arc.certified clipL2LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL2LD0

def clipL2LD1 : Patch := ⟨(-13/25),(189/100),(100/73),(-100/73),0,(4/15),0,0,0,0⟩
theorem certifyL2LD1 (t : ℝ) (l : (36947/100000) ≤ t) (h : t ≤ (9477/12500)) : clipL2LD1.OK t := by
  apply Arc.certified clipL2LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL2LD1

def clipL2LD2 : Patch := ⟨(-13/25),(189/100),1,0,0,(4/15),0,0,0,0⟩
theorem certifyL2LD2 (t : ℝ) (l : (15163/20000) ≤ t) (h : t ≤ 1) : clipL2LD2.OK t := by
  apply Arc.certified clipL2LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL2LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL2LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL2LD2

theorem joinL2LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL2.At true true t := by
  obtain ⟨z,s,_⟩ := seamL2LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL2LD1 (a:=(15163/20000)) (b:=(9477/12500)) (by norm_num)
    (by norm_num [clipL2LD1,Patch.loss,X,Y]) (by norm_num [clipL2LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL2.join 3 (certifyL2LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
      all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2LD0, bookL2, rowL2,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL2LD0,bookL2,rowL2,signedX,signedY,signCoord]
      ring
    · norm_num [clipL2LD0,bookL2,signCoord]
    · norm_num [clipL2LD0,bookL2,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL2.join 2 (certifyL2LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
      all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2LD1, bookL2, rowL2,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL2LD1,bookL2,rowL2,signedX,signedY,signCoord]
      ring
    · norm_num [clipL2LD1,bookL2,signCoord]
    · norm_num [clipL2LD1,bookL2,signCoord]
  refine bookL2.join 2 (certifyL2LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · simp only [Layout.Allowed,bookL2, rowL2, Bool.false_eq_true, ite_false]
    refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
    all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL2LD2, bookL2, rowL2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL2LD2,bookL2,rowL2,signedX,signedY,signCoord]
  · norm_num [clipL2LD2,bookL2,signCoord]
  · norm_num [clipL2LD2,bookL2,signCoord]
theorem raysL2 : bookL2.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL2RU t lo hi
  · exact joinL2RD t lo hi
  · exact joinL2LU t lo hi
  exact joinL2LD t lo hi
#print axioms raysL2
end
end Piercing.Simplified

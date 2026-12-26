import ArcRoot
import NearL3
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL3 : Layout := ⟨rowL3,![((43/100),(9/5)),((38/25),(-3/100)),((21/50),(-19/10)),((-41/100),(1/25))],(2500/803),(Arc.root (9039/10000)),(Arc.root (38296209271/40000000000))⟩
theorem edgesL3 : AllEdges bookL3.R bookL3.p := by
  apply six
  · norm_num [Side,bookL3];exact nearL3_01
  · norm_num [Side,bookL3];exact nearL3_02
  · norm_num [Side,bookL3];exact nearL3_30
  · norm_num [Side,bookL3];exact nearL3_12
  · norm_num [Side,bookL3];exact nearL3_13
  · norm_num [Side,bookL3];exact nearL3_23

def clipL3RU0 : Patch := ⟨(38/25),(-3/100),1,0,0,(803/2500),0,0,0,0⟩
theorem seamL3RU : ∃ t, Arc.Seam clipL3RU0 (101263371/40000000) (72485833/40000000) (16051/50000) (32103/100000) t ∧
    Tied bookL3.p (101263371/40000000) (72485833/40000000) 1 0 := by
  have c : Arc.CutOK clipL3RU0 (101263371/40000000) (72485833/40000000) (16051/50000) (32103/100000) (778331/250000) := by
    norm_num [Arc.CutOK,clipL3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL3RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL3,Fin.forall_fin_succ]⟩
#print axioms seamL3RU
theorem certifyL3RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (32103/100000)) : clipL3RU0.OK t := by
  apply Arc.certified clipL3RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL3RU0

def clipL3RU1 : Patch := ⟨(43/100),(9/5),1,0,0,(803/2500),0,0,0,0⟩
theorem certifyL3RU1 (t : ℝ) (l : (16051/50000) ≤ t) (h : t ≤ 1) : clipL3RU1.OK t := by
  apply Arc.certified clipL3RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL3RU1

theorem joinL3RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL3.At false false t := by
  obtain ⟨z,s,_⟩ := seamL3RU
  rcases le_total t z with uz|lz
  · refine bookL3.join 1 (certifyL3RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL3, rowL3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3RU0, bookL3, rowL3,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL3RU0,bookL3,rowL3,signedX,signedY,signCoord]
    · norm_num [clipL3RU0,bookL3,signCoord]
    · norm_num [clipL3RU0,bookL3,signCoord]
  refine bookL3.join 0 (certifyL3RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL3, rowL3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3RU1, bookL3, rowL3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL3RU1,bookL3,rowL3,signedX,signedY,signCoord]
  · norm_num [clipL3RU1,bookL3,signCoord]
  · norm_num [clipL3RU1,bookL3,signCoord]

def clipL3RD0 : Patch := ⟨(38/25),(3/100),1,0,0,(803/2500),0,0,0,0⟩
theorem seamL3RD : ∃ t, Arc.Seam clipL3RD0 (499014017/200000000) (37242001/20000000) (16601/50000) (33203/100000) t ∧
    Tied bookL3.p (499014017/200000000) (-37242001/20000000) 1 2 := by
  have c : Arc.CutOK clipL3RD0 (499014017/200000000) (37242001/20000000) (16601/50000) (33203/100000) (778331/250000) := by
    norm_num [Arc.CutOK,clipL3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL3RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL3,Fin.forall_fin_succ]⟩
#print axioms seamL3RD
theorem certifyL3RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (33203/100000)) : clipL3RD0.OK t := by
  apply Arc.certified clipL3RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL3RD0

def clipL3RD1 : Patch := ⟨(21/50),(19/10),1,0,0,(803/2500),0,0,0,0⟩
theorem certifyL3RD1 (t : ℝ) (l : (16601/50000) ≤ t) (h : t ≤ 1) : clipL3RD1.OK t := by
  apply Arc.certified clipL3RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL3RD1

theorem joinL3RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL3.At false true t := by
  obtain ⟨z,s,_⟩ := seamL3RD
  rcases le_total t z with uz|lz
  · refine bookL3.join 1 (certifyL3RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL3, rowL3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3RD0, bookL3, rowL3,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL3RD0,bookL3,rowL3,signedX,signedY,signCoord]
    · norm_num [clipL3RD0,bookL3,signCoord]
    · norm_num [clipL3RD0,bookL3,signCoord]
  refine bookL3.join 2 (certifyL3RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL3, rowL3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3RD1, bookL3, rowL3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL3RD1,bookL3,rowL3,signedX,signedY,signCoord]
  · norm_num [clipL3RD1,bookL3,signCoord]
  · norm_num [clipL3RD1,bookL3,signCoord]

def clipL3LU0 : Patch := ⟨(41/100),(1/25),(100/69),(-100/69),0,(4/15),(24893/250000),((Arc.root (9039/10000))/(2500/803)),0,0⟩
theorem seamL3LU : ∃ t, Arc.Seam clipL3LU0 (36564279/12500000) (116043169/50000000) (8713/25000) (34853/100000) t ∧
    Tied bookL3.p (-36564279/12500000) (116043169/50000000) 3 0 := by
  have c : Arc.CutOK clipL3LU0 (36564279/12500000) (116043169/50000000) (8713/25000) (34853/100000) (1867007/500000) := by
    have zr : Arc.root (9039/10000) ≤ (950737/1000000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL3LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL3,Fin.forall_fin_succ]⟩
#print axioms seamL3LU
theorem certifyL3LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (34853/100000)) : clipL3LU0.OK t := by
  have zr : Arc.root (9039/10000) ≤ (950737/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9039/10000) ^2=(9039/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL3LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL3LU0 (L:=(4/15))
    · norm_num [clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL3LU0 (L:=(750856434832823/2803682902250000))
    · norm_num [clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL3LU0

def clipL3LU1 : Patch := ⟨(-43/100),(9/5),(100/69),(-100/69),0,(4/15),(24893/250000),((Arc.root (9039/10000))/(2500/803)),0,0⟩
theorem certifyL3LU1 (t : ℝ) (l : (8713/25000) ≤ t) (h : t ≤ (2268/3125)) : clipL3LU1.OK t := by
  have zr : Arc.root (9039/10000) ≤ (950737/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9039/10000) ^2=(9039/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL3LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL3LU1 (L:=(23463840661349/87614546125000))
    · norm_num [clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL3LU1 (L:=(2394458518771/7454724500000))
    · norm_num [clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL3LU1

def clipL3LU2 : Patch := ⟨(-43/100),(9/5),1,0,0,(803/2500),0,0,0,0⟩
theorem certifyL3LU2 (t : ℝ) (l : (2903/4000) ≤ t) (h : t ≤ 1) : clipL3LU2.OK t := by
  apply Arc.certified clipL3LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL3LU2

theorem joinL3LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL3.At true false t := by
  obtain ⟨z,s,_⟩ := seamL3LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL3LU1 (a:=(2903/4000)) (b:=(2268/3125)) (by norm_num)
    (by norm_num [clipL3LU1,Patch.loss,X,Y]) (by norm_num [clipL3LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL3.join 3 (certifyL3LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL3, rowL3, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL3LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3LU0, bookL3, rowL3]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL3LU0,bookL3,rowL3,signedX,signedY,signCoord]
      ring
    · norm_num [clipL3LU0,bookL3,signCoord]
    · norm_num [clipL3LU0,bookL3,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL3.join 0 (certifyL3LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL3, rowL3, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL3LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3LU1, bookL3, rowL3]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL3LU1,bookL3,rowL3,signedX,signedY,signCoord]
      ring
    · norm_num [clipL3LU1,bookL3,signCoord]
    · norm_num [clipL3LU1,bookL3,signCoord]
  refine bookL3.join 0 (certifyL3LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL3, rowL3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3LU2, bookL3, rowL3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL3LU2,bookL3,rowL3,signedX,signedY,signCoord]
  · norm_num [clipL3LU2,bookL3,signCoord]
  · norm_num [clipL3LU2,bookL3,signCoord]

def clipL3LD0 : Patch := ⟨(41/100),(-1/25),(100/69),(-100/69),0,(4/15),(24893/250000),((Arc.root (9039/10000))/(2500/803)),0,0⟩
theorem seamL3LD : ∃ t, Arc.Seam clipL3LD0 (301937367/100000000) (444786613/200000000) (8213/25000) (32853/100000) t ∧
    Tied bookL3.p (-301937367/100000000) (-444786613/200000000) 3 2 := by
  have c : Arc.CutOK clipL3LD0 (301937367/100000000) (444786613/200000000) (8213/25000) (32853/100000) (3749999/1000000) := by
    have zr : Arc.root (9039/10000) ≤ (950737/1000000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL3LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL3,Fin.forall_fin_succ]⟩
#print axioms seamL3LD
theorem certifyL3LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (32853/100000)) : clipL3LD0.OK t := by
  have zr : Arc.root (9039/10000) ≤ (950737/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9039/10000) ^2=(9039/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL3LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL3LD0 (L:=(4/15))
    · norm_num [clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL3LD0 (L:=(4/15))
    · norm_num [clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL3LD0

def clipL3LD1 : Patch := ⟨(-21/50),(19/10),(100/69),(-100/69),0,(4/15),(24893/250000),((Arc.root (9039/10000))/(2500/803)),0,0⟩
theorem certifyL3LD1 (t : ℝ) (l : (8213/25000) ≤ t) (h : t ≤ (2268/3125)) : clipL3LD1.OK t := by
  have zr : Arc.root (9039/10000) ≤ (950737/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9039/10000) ^2=(9039/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL3LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL3LD1 (L:=(4/15))
    · norm_num [clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL3LD1 (L:=(2394458518771/7454724500000))
    · norm_num [clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL3LD1

def clipL3LD2 : Patch := ⟨(-21/50),(19/10),1,0,0,(803/2500),0,0,0,0⟩
theorem certifyL3LD2 (t : ℝ) (l : (2903/4000) ≤ t) (h : t ≤ 1) : clipL3LD2.OK t := by
  apply Arc.certified clipL3LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL3LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL3LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL3LD2

theorem joinL3LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL3.At true true t := by
  obtain ⟨z,s,_⟩ := seamL3LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL3LD1 (a:=(2903/4000)) (b:=(2268/3125)) (by norm_num)
    (by norm_num [clipL3LD1,Patch.loss,X,Y]) (by norm_num [clipL3LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL3.join 3 (certifyL3LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL3, rowL3, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL3LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3LD0, bookL3, rowL3]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL3LD0,bookL3,rowL3,signedX,signedY,signCoord]
      ring
    · norm_num [clipL3LD0,bookL3,signCoord]
    · norm_num [clipL3LD0,bookL3,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL3.join 2 (certifyL3LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL3, rowL3, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL3LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3LD1, bookL3, rowL3]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL3LD1,bookL3,rowL3,signedX,signedY,signCoord]
      ring
    · norm_num [clipL3LD1,bookL3,signCoord]
    · norm_num [clipL3LD1,bookL3,signCoord]
  refine bookL3.join 2 (certifyL3LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL3, rowL3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL3LD2, bookL3, rowL3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL3LD2,bookL3,rowL3,signedX,signedY,signCoord]
  · norm_num [clipL3LD2,bookL3,signCoord]
  · norm_num [clipL3LD2,bookL3,signCoord]
theorem raysL3 : bookL3.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL3RU t lo hi
  · exact joinL3RD t lo hi
  · exact joinL3LU t lo hi
  exact joinL3LD t lo hi
#print axioms raysL3
end
end Piercing.Simplified

import ArcRoot
import NearL6
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL6 : Layout := ⟨rowL6,![((17/50),(93/50)),((7/5),(-1/50)),((9/25),(-19/10)),((-51/100),(1/20))],(1250/319),(Arc.root (504/625)),(Arc.root (622174239/625000000))⟩
theorem edgesL6 : AllEdges bookL6.R bookL6.p := by
  apply six
  · norm_num [Side,bookL6];exact nearL6_01
  · norm_num [Side,bookL6];exact nearL6_02
  · norm_num [Side,bookL6];exact nearL6_30
  · norm_num [Side,bookL6];exact nearL6_12
  · norm_num [Side,bookL6];exact nearL6_13
  · norm_num [Side,bookL6];exact nearL6_23

def clipL6RU0 : Patch := ⟨(7/5),(-1/50),1,0,0,(319/1250),0,0,0,0⟩
theorem seamL6RU : ∃ t, Arc.Seam clipL6RU0 (40174941/12500000) (56040359/25000000) (7857/25000) (31429/100000) t ∧
    Tied bookL6.p (40174941/12500000) (56040359/25000000) 1 0 := by
  have c : Arc.CutOK clipL6RU0 (40174941/12500000) (56040359/25000000) (7857/25000) (31429/100000) (1959247/500000) := by
    norm_num [Arc.CutOK,clipL6RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL6RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL6,Fin.forall_fin_succ]⟩
#print axioms seamL6RU
theorem certifyL6RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (31429/100000)) : clipL6RU0.OK t := by
  apply Arc.certified clipL6RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL6RU0

def clipL6RU1 : Patch := ⟨(17/50),(93/50),1,0,0,(319/1250),0,0,0,0⟩
theorem certifyL6RU1 (t : ℝ) (l : (7857/25000) ≤ t) (h : t ≤ 1) : clipL6RU1.OK t := by
  apply Arc.certified clipL6RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL6RU1

theorem joinL6RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL6.At false false t := by
  obtain ⟨z,s,_⟩ := seamL6RU
  rcases le_total t z with uz|lz
  · refine bookL6.join 1 (certifyL6RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL6, rowL6, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6RU0, bookL6, rowL6,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL6RU0,bookL6,rowL6,signedX,signedY,signCoord]
    · norm_num [clipL6RU0,bookL6,signCoord]
    · norm_num [clipL6RU0,bookL6,signCoord]
  refine bookL6.join 0 (certifyL6RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL6, rowL6, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6RU1, bookL6, rowL6,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL6RU1,bookL6,rowL6,signedX,signedY,signCoord]
  · norm_num [clipL6RU1,bookL6,signCoord]
  · norm_num [clipL6RU1,bookL6,signCoord]

def clipL6RD0 : Patch := ⟨(7/5),(1/50),1,0,0,(319/1250),0,0,0,0⟩
theorem seamL6RD : ∃ t, Arc.Seam clipL6RD0 (80229757/25000000) (28106103/12500000) (6309/20000) (15773/50000) t ∧
    Tied bookL6.p (80229757/25000000) (-28106103/12500000) 1 2 := by
  have c : Arc.CutOK clipL6RD0 (80229757/25000000) (28106103/12500000) (6309/20000) (15773/50000) (1959247/500000) := by
    norm_num [Arc.CutOK,clipL6RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL6RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL6,Fin.forall_fin_succ]⟩
#print axioms seamL6RD
theorem certifyL6RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (15773/50000)) : clipL6RD0.OK t := by
  apply Arc.certified clipL6RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL6RD0

def clipL6RD1 : Patch := ⟨(9/25),(19/10),1,0,0,(319/1250),0,0,0,0⟩
theorem certifyL6RD1 (t : ℝ) (l : (6309/20000) ≤ t) (h : t ≤ 1) : clipL6RD1.OK t := by
  apply Arc.certified clipL6RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL6RD1

theorem joinL6RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL6.At false true t := by
  obtain ⟨z,s,_⟩ := seamL6RD
  rcases le_total t z with uz|lz
  · refine bookL6.join 1 (certifyL6RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL6, rowL6, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6RD0, bookL6, rowL6,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL6RD0,bookL6,rowL6,signedX,signedY,signCoord]
    · norm_num [clipL6RD0,bookL6,signCoord]
    · norm_num [clipL6RD0,bookL6,signCoord]
  refine bookL6.join 2 (certifyL6RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL6, rowL6, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6RD1, bookL6, rowL6,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL6RD1,bookL6,rowL6,signedX,signedY,signCoord]
  · norm_num [clipL6RD1,bookL6,signCoord]
  · norm_num [clipL6RD1,bookL6,signCoord]

def clipL6LU0 : Patch := ⟨(51/100),(1/20),(25/14),(-25/14),0,(319/1250),(3509/31250),((Arc.root (504/625))/(1250/319)),0,0⟩
theorem seamL6LU : ∃ t, Arc.Seam clipL6LU0 (622925193/200000000) (95110101/40000000) (33807/100000) (2113/6250) t ∧
    Tied bookL6.p (-622925193/200000000) (95110101/40000000) 3 0 := by
  have c : Arc.CutOK clipL6LU0 (622925193/200000000) (95110101/40000000) (33807/100000) (2113/6250) (1959247/500000) := by
    have zr : Arc.root (504/625) ≤ (448999/500000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL6LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL6,Fin.forall_fin_succ]⟩
#print axioms seamL6LU
theorem certifyL6LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (2113/6250)) : clipL6LU0.OK t := by
  have zr : Arc.root (504/625) ≤ (448999/500000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (504/625) ^2=(504/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL6LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL6LU0 (L:=(319/1250))
    · norm_num [clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL6LU0 (L:=(319/1250))
    · norm_num [clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL6LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL6LU0

def clipL6LU1 : Patch := ⟨(-17/50),(93/50),(25/14),(-25/14),0,(319/1250),(3509/31250),((Arc.root (504/625))/(1250/319)),0,0⟩
theorem certifyL6LU1 (t : ℝ) (l : (33807/100000) ≤ t) (h : t ≤ (62361/100000)) : clipL6LU1.OK t := by
  have zr : Arc.root (504/625) ≤ (448999/500000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (504/625) ^2=(504/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL6LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL6LU1 (L:=(319/1250))
    · norm_num [clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL6LU1 (L:=(110763954806021/434027947531250))
    · norm_num [clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL6LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL6LU1

def clipL6LU2 : Patch := ⟨(-17/50),(93/50),1,0,0,(319/1250),0,0,0,0⟩
theorem certifyL6LU2 (t : ℝ) (l : (1559/2500) ≤ t) (h : t ≤ 1) : clipL6LU2.OK t := by
  apply Arc.certified clipL6LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL6LU2

theorem joinL6LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL6.At true false t := by
  obtain ⟨z,s,_⟩ := seamL6LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL6LU1 (a:=(1559/2500)) (b:=(62361/100000)) (by norm_num)
    (by norm_num [clipL6LU1,Patch.loss,X,Y]) (by norm_num [clipL6LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL6.join 3 (certifyL6LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL6, rowL6, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL6LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6LU0, bookL6, rowL6]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL6LU0,bookL6,rowL6,signedX,signedY,signCoord]
      ring
    · norm_num [clipL6LU0,bookL6,signCoord]
    · norm_num [clipL6LU0,bookL6,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL6.join 0 (certifyL6LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL6, rowL6, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL6LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6LU1, bookL6, rowL6]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL6LU1,bookL6,rowL6,signedX,signedY,signCoord]
      ring
    · norm_num [clipL6LU1,bookL6,signCoord]
    · norm_num [clipL6LU1,bookL6,signCoord]
  refine bookL6.join 0 (certifyL6LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL6, rowL6, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6LU2, bookL6, rowL6,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL6LU2,bookL6,rowL6,signedX,signedY,signCoord]
  · norm_num [clipL6LU2,bookL6,signCoord]
  · norm_num [clipL6LU2,bookL6,signCoord]

def clipL6LD0 : Patch := ⟨(51/100),(-1/20),(25/14),(-25/14),0,(319/1250),(3509/31250),((Arc.root (504/625))/(1250/319)),0,0⟩
theorem seamL6LD : ∃ t, Arc.Seam clipL6LD0 (31686633/10000000) (115262489/50000000) (32527/100000) (2033/6250) t ∧
    Tied bookL6.p (-31686633/10000000) (-115262489/50000000) 3 2 := by
  have c : Arc.CutOK clipL6LD0 (31686633/10000000) (115262489/50000000) (32527/100000) (2033/6250) (783699/200000) := by
    have zr : Arc.root (504/625) ≤ (448999/500000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL6LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL6,Fin.forall_fin_succ]⟩
#print axioms seamL6LD
theorem certifyL6LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (2033/6250)) : clipL6LD0.OK t := by
  have zr : Arc.root (504/625) ≤ (448999/500000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (504/625) ^2=(504/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL6LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL6LD0 (L:=(319/1250))
    · norm_num [clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL6LD0 (L:=(319/1250))
    · norm_num [clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL6LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL6LD0

def clipL6LD1 : Patch := ⟨(-9/25),(19/10),(25/14),(-25/14),0,(319/1250),(3509/31250),((Arc.root (504/625))/(1250/319)),0,0⟩
theorem certifyL6LD1 (t : ℝ) (l : (32527/100000) ≤ t) (h : t ≤ (62361/100000)) : clipL6LD1.OK t := by
  have zr : Arc.root (504/625) ≤ (448999/500000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (504/625) ^2=(504/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL6LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL6LD1 (L:=(319/1250))
    · norm_num [clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL6LD1 (L:=(110763954806021/434027947531250))
    · norm_num [clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL6LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL6LD1

def clipL6LD2 : Patch := ⟨(-9/25),(19/10),1,0,0,(319/1250),0,0,0,0⟩
theorem certifyL6LD2 (t : ℝ) (l : (1559/2500) ≤ t) (h : t ≤ 1) : clipL6LD2.OK t := by
  apply Arc.certified clipL6LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL6LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL6LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL6LD2

theorem joinL6LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL6.At true true t := by
  obtain ⟨z,s,_⟩ := seamL6LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL6LD1 (a:=(1559/2500)) (b:=(62361/100000)) (by norm_num)
    (by norm_num [clipL6LD1,Patch.loss,X,Y]) (by norm_num [clipL6LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL6.join 3 (certifyL6LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL6, rowL6, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL6LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6LD0, bookL6, rowL6]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL6LD0,bookL6,rowL6,signedX,signedY,signCoord]
      ring
    · norm_num [clipL6LD0,bookL6,signCoord]
    · norm_num [clipL6LD0,bookL6,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL6.join 2 (certifyL6LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL6, rowL6, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL6LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6LD1, bookL6, rowL6]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL6LD1,bookL6,rowL6,signedX,signedY,signCoord]
      ring
    · norm_num [clipL6LD1,bookL6,signCoord]
    · norm_num [clipL6LD1,bookL6,signCoord]
  refine bookL6.join 2 (certifyL6LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL6, rowL6, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL6LD2, bookL6, rowL6,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL6LD2,bookL6,rowL6,signedX,signedY,signCoord]
  · norm_num [clipL6LD2,bookL6,signCoord]
  · norm_num [clipL6LD2,bookL6,signCoord]
theorem raysL6 : bookL6.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL6RU t lo hi
  · exact joinL6RD t lo hi
  · exact joinL6LU t lo hi
  exact joinL6LD t lo hi
#print axioms raysL6
end
end Piercing.Simplified

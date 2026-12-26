import ArcRoot
import NearL4
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL4 : Layout := ⟨rowL4,![((71/200),(917/500)),((1541/1000),(-11/250)),((193/500),(-181/100)),((-201/500),(19/500))],(2500/759),(Arc.root (544/625)),(Arc.root (2440663791/2500000000))⟩
theorem edgesL4 : AllEdges bookL4.R bookL4.p := by
  apply six
  · norm_num [Side,bookL4];exact nearL4_01
  · norm_num [Side,bookL4];exact nearL4_02
  · norm_num [Side,bookL4];exact nearL4_30
  · norm_num [Side,bookL4];exact nearL4_12
  · norm_num [Side,bookL4];exact nearL4_13
  · norm_num [Side,bookL4];exact nearL4_23

def clipL4RU0 : Patch := ⟨(1541/1000),(-11/250),1,0,0,(759/2500),0,0,0,0⟩
theorem seamL4RU : ∃ t, Arc.Seam clipL4RU0 (2643102519/1000000000) (1965496053/1000000000) (16553/50000) (33107/100000) t ∧
    Tied bookL4.p (2643102519/1000000000) (1965496053/1000000000) 1 0 := by
  have c : Arc.CutOK clipL4RU0 (2643102519/1000000000) (1965496053/1000000000) (16553/50000) (33107/100000) (3293807/1000000) := by
    norm_num [Arc.CutOK,clipL4RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL4RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL4,Fin.forall_fin_succ]⟩
#print axioms seamL4RU
theorem certifyL4RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (33107/100000)) : clipL4RU0.OK t := by
  apply Arc.certified clipL4RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL4RU0

def clipL4RU1 : Patch := ⟨(71/200),(917/500),1,0,0,(759/2500),0,0,0,0⟩
theorem certifyL4RU1 (t : ℝ) (l : (16553/50000) ≤ t) (h : t ≤ 1) : clipL4RU1.OK t := by
  apply Arc.certified clipL4RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL4RU1

theorem joinL4RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL4.At false false t := by
  obtain ⟨z,s,_⟩ := seamL4RU
  rcases le_total t z with uz|lz
  · refine bookL4.join 1 (certifyL4RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL4, rowL4, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4RU0, bookL4, rowL4,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL4RU0,bookL4,rowL4,signedX,signedY,signCoord]
    · norm_num [clipL4RU0,bookL4,signCoord]
    · norm_num [clipL4RU0,bookL4,signCoord]
  refine bookL4.join 0 (certifyL4RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL4, rowL4, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4RU1, bookL4, rowL4,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL4RU1,bookL4,rowL4,signedX,signedY,signCoord]
  · norm_num [clipL4RU1,bookL4,signCoord]
  · norm_num [clipL4RU1,bookL4,signCoord]

def clipL4RD0 : Patch := ⟨(1541/1000),(11/250),1,0,0,(759/2500),0,0,0,0⟩
theorem seamL4RD : ∃ t, Arc.Seam clipL4RD0 (1306381051/500000000) (401130207/200000000) (8489/25000) (33957/100000) t ∧
    Tied bookL4.p (1306381051/500000000) (-401130207/200000000) 1 2 := by
  have c : Arc.CutOK clipL4RD0 (1306381051/500000000) (401130207/200000000) (8489/25000) (33957/100000) (1646903/500000) := by
    norm_num [Arc.CutOK,clipL4RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL4RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL4,Fin.forall_fin_succ]⟩
#print axioms seamL4RD
theorem certifyL4RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (33957/100000)) : clipL4RD0.OK t := by
  apply Arc.certified clipL4RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL4RD0

def clipL4RD1 : Patch := ⟨(193/500),(181/100),1,0,0,(759/2500),0,0,0,0⟩
theorem certifyL4RD1 (t : ℝ) (l : (8489/25000) ≤ t) (h : t ≤ 1) : clipL4RD1.OK t := by
  apply Arc.certified clipL4RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL4RD1

theorem joinL4RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL4.At false true t := by
  obtain ⟨z,s,_⟩ := seamL4RD
  rcases le_total t z with uz|lz
  · refine bookL4.join 1 (certifyL4RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL4, rowL4, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4RD0, bookL4, rowL4,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL4RD0,bookL4,rowL4,signedX,signedY,signCoord]
    · norm_num [clipL4RD0,bookL4,signCoord]
    · norm_num [clipL4RD0,bookL4,signCoord]
  refine bookL4.join 2 (certifyL4RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL4, rowL4, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4RD1, bookL4, rowL4,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL4RD1,bookL4,rowL4,signedX,signedY,signCoord]
  · norm_num [clipL4RD1,bookL4,signCoord]
  · norm_num [clipL4RD1,bookL4,signCoord]

def clipL4LU0 : Patch := ⟨(201/500),(19/500),(25/16),(-25/16),0,(4/15),(6831/62500),((Arc.root (544/625))/(2500/759)),0,0⟩
theorem seamL4LU : ∃ t, Arc.Seam clipL4LU0 (379182887/125000000) (1102337991/500000000) (13/40) (32501/100000) t ∧
    Tied bookL4.p (-379182887/125000000) (1102337991/500000000) 3 0 := by
  have c : Arc.CutOK clipL4LU0 (379182887/125000000) (1102337991/500000000) (13/40) (32501/100000) (3749999/1000000) := by
    have zr : Arc.root (544/625) ≤ (932953/1000000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL4LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL4,Fin.forall_fin_succ]⟩
#print axioms seamL4LU
theorem certifyL4LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (32501/100000)) : clipL4LU0.OK t := by
  have zr : Arc.root (544/625) ≤ (932953/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (544/625) ^2=(544/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL4LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL4LU0 (L:=(4/15))
    · norm_num [clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL4LU0 (L:=(4/15))
    · norm_num [clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL4LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL4LU0

def clipL4LU1 : Patch := ⟨(-71/200),(917/500),(25/16),(-25/16),0,(4/15),(6831/62500),((Arc.root (544/625))/(2500/759)),0,0⟩
theorem certifyL4LU1 (t : ℝ) (l : (13/40) ≤ t) (h : t ≤ (343/500)) : clipL4LU1.OK t := by
  have zr : Arc.root (544/625) ≤ (932953/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (544/625) ^2=(544/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL4LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL4LU1 (L:=(4/15))
    · norm_num [clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL4LU1 (L:=(279045772401/919122500000))
    · norm_num [clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL4LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL4LU1

def clipL4LU2 : Patch := ⟨(-71/200),(917/500),1,0,0,(759/2500),0,0,0,0⟩
theorem certifyL4LU2 (t : ℝ) (l : (68599/100000) ≤ t) (h : t ≤ 1) : clipL4LU2.OK t := by
  apply Arc.certified clipL4LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL4LU2

theorem joinL4LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL4.At true false t := by
  obtain ⟨z,s,_⟩ := seamL4LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL4LU1 (a:=(68599/100000)) (b:=(343/500)) (by norm_num)
    (by norm_num [clipL4LU1,Patch.loss,X,Y]) (by norm_num [clipL4LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL4.join 3 (certifyL4LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL4, rowL4, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL4LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4LU0, bookL4, rowL4]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL4LU0,bookL4,rowL4,signedX,signedY,signCoord]
      ring
    · norm_num [clipL4LU0,bookL4,signCoord]
    · norm_num [clipL4LU0,bookL4,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL4.join 0 (certifyL4LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL4, rowL4, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL4LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4LU1, bookL4, rowL4]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL4LU1,bookL4,rowL4,signedX,signedY,signCoord]
      ring
    · norm_num [clipL4LU1,bookL4,signCoord]
    · norm_num [clipL4LU1,bookL4,signCoord]
  refine bookL4.join 0 (certifyL4LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL4, rowL4, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4LU2, bookL4, rowL4,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL4LU2,bookL4,rowL4,signedX,signedY,signCoord]
  · norm_num [clipL4LU2,bookL4,signCoord]
  · norm_num [clipL4LU2,bookL4,signCoord]

def clipL4LD0 : Patch := ⟨(201/500),(-19/500),(25/16),(-25/16),0,(4/15),(6831/62500),((Arc.root (544/625))/(2500/759)),0,0⟩
theorem seamL4LD : ∃ t, Arc.Seam clipL4LD0 (95288713/31250000) (136425331/62500000) (32103/100000) (4013/12500) t ∧
    Tied bookL4.p (-95288713/31250000) (-136425331/62500000) 3 2 := by
  have c : Arc.CutOK clipL4LD0 (95288713/31250000) (136425331/62500000) (32103/100000) (4013/12500) (3749999/1000000) := by
    have zr : Arc.root (544/625) ≤ (932953/1000000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL4LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL4,Fin.forall_fin_succ]⟩
#print axioms seamL4LD
theorem certifyL4LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (4013/12500)) : clipL4LD0.OK t := by
  have zr : Arc.root (544/625) ≤ (932953/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (544/625) ^2=(544/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL4LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL4LD0 (L:=(4/15))
    · norm_num [clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL4LD0 (L:=(4/15))
    · norm_num [clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL4LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL4LD0

def clipL4LD1 : Patch := ⟨(-193/500),(181/100),(25/16),(-25/16),0,(4/15),(6831/62500),((Arc.root (544/625))/(2500/759)),0,0⟩
theorem certifyL4LD1 (t : ℝ) (l : (32103/100000) ≤ t) (h : t ≤ (343/500)) : clipL4LD1.OK t := by
  have zr : Arc.root (544/625) ≤ (932953/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (544/625) ^2=(544/625) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL4LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL4LD1 (L:=(4/15))
    · norm_num [clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL4LD1 (L:=(279045772401/919122500000))
    · norm_num [clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL4LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL4LD1

def clipL4LD2 : Patch := ⟨(-193/500),(181/100),1,0,0,(759/2500),0,0,0,0⟩
theorem certifyL4LD2 (t : ℝ) (l : (68599/100000) ≤ t) (h : t ≤ 1) : clipL4LD2.OK t := by
  apply Arc.certified clipL4LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL4LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL4LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL4LD2

theorem joinL4LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL4.At true true t := by
  obtain ⟨z,s,_⟩ := seamL4LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL4LD1 (a:=(68599/100000)) (b:=(343/500)) (by norm_num)
    (by norm_num [clipL4LD1,Patch.loss,X,Y]) (by norm_num [clipL4LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL4.join 3 (certifyL4LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL4, rowL4, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL4LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4LD0, bookL4, rowL4]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL4LD0,bookL4,rowL4,signedX,signedY,signCoord]
      ring
    · norm_num [clipL4LD0,bookL4,signCoord]
    · norm_num [clipL4LD0,bookL4,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL4.join 2 (certifyL4LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL4, rowL4, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL4LD1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4LD1, bookL4, rowL4]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL4LD1,bookL4,rowL4,signedX,signedY,signCoord]
      ring
    · norm_num [clipL4LD1,bookL4,signCoord]
    · norm_num [clipL4LD1,bookL4,signCoord]
  refine bookL4.join 2 (certifyL4LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL4, rowL4, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL4LD2, bookL4, rowL4,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL4LD2,bookL4,rowL4,signedX,signedY,signCoord]
  · norm_num [clipL4LD2,bookL4,signCoord]
  · norm_num [clipL4LD2,bookL4,signCoord]
theorem raysL4 : bookL4.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL4RU t lo hi
  · exact joinL4RD t lo hi
  · exact joinL4LU t lo hi
  exact joinL4LD t lo hi
#print axioms raysL4
end
end Piercing.Simplified

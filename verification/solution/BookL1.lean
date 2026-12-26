import ArcRoot
import NearL1
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL1 : Layout := ⟨rowL1,![((41/100),(7/4)),((77/50),(3/20)),((61/100),(-2)),((-2/5),(-7/100))],(2500/979),(Arc.root (24/25)),(Arc.root (22500439/25000000))⟩
theorem edgesL1 : AllEdges bookL1.R bookL1.p := by
  apply six
  · norm_num [Side,bookL1];exact nearL1_01
  · norm_num [Side,bookL1];exact nearL1_02
  · norm_num [Side,bookL1];exact nearL1_30
  · norm_num [Side,bookL1];exact nearL1_12
  · norm_num [Side,bookL1];exact nearL1_13
  · norm_num [Side,bookL1];exact nearL1_23

def clipL1RU0 : Patch := ⟨(77/50),(3/20),1,0,0,(979/2500),0,0,0,0⟩
theorem seamL1RU : ∃ t, Arc.Seam clipL1RU0 (305529/156250) (164239733/100000000) (4553/12500) (1457/4000) t ∧
    Tied bookL1.p (305529/156250) (164239733/100000000) 1 0 := by
  have c : Arc.CutOK clipL1RU0 (305529/156250) (164239733/100000000) (4553/12500) (1457/4000) (20429/8000) := by
    norm_num [Arc.CutOK,clipL1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL1RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL1,Fin.forall_fin_succ]⟩
#print axioms seamL1RU
theorem certifyL1RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (1457/4000)) : clipL1RU0.OK t := by
  apply Arc.certified clipL1RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL1RU0

def clipL1RU1 : Patch := ⟨(41/100),(7/4),1,0,0,(979/2500),0,0,0,0⟩
theorem certifyL1RU1 (t : ℝ) (l : (4553/12500) ≤ t) (h : t ≤ 1) : clipL1RU1.OK t := by
  apply Arc.certified clipL1RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL1RU1

theorem joinL1RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL1.At false false t := by
  obtain ⟨z,s,_⟩ := seamL1RU
  rcases le_total t z with uz|lz
  · refine bookL1.join 1 (certifyL1RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL1, rowL1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1RU0, bookL1, rowL1,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL1RU0,bookL1,rowL1,signedX,signedY,signCoord]
    · norm_num [clipL1RU0,bookL1,signCoord]
    · norm_num [clipL1RU0,bookL1,signCoord]
  refine bookL1.join 0 (certifyL1RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL1, rowL1, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1RU1, bookL1, rowL1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL1RU1,bookL1,rowL1,signedX,signedY,signCoord]
  · norm_num [clipL1RU1,bookL1,signCoord]
  · norm_num [clipL1RU1,bookL1,signCoord]

def clipL1RD0 : Patch := ⟨(77/50),(-3/20),1,0,0,(4/15),((Arc.root (22500439/25000000))/(2500/979)),(-1547799/12500000),0,0⟩
theorem seamL1RD : ∃ t, Arc.Seam clipL1RD0 (130092329/40000000) (373362479/200000000) (26659/100000) (1333/5000) t ∧
    Tied bookL1.p (130092329/40000000) (-373362479/200000000) 1 2 := by
  have c : Arc.CutOK clipL1RD0 (130092329/40000000) (373362479/200000000) (26659/100000) (1333/5000) (3749999/1000000) := by
    have zr : Arc.root (22500439/25000000) ≤ (948693/1000000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL1RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL1,Fin.forall_fin_succ]⟩
#print axioms seamL1RD
theorem certifyL1RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (1333/5000)) : clipL1RD0.OK t := by
  have zr : Arc.root (22500439/25000000) ≤ (948693/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (22500439/25000000) ^2=(22500439/25000000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL1RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL1RD0 (L:=(928770447/2500000000))
    · norm_num [clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL1RD0 (L:=(4/15))
    · norm_num [clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL1RD0

def clipL1RD1 : Patch := ⟨(61/100),2,1,0,0,(4/15),((Arc.root (22500439/25000000))/(2500/979)),(-1547799/12500000),0,0⟩
theorem certifyL1RD1 (t : ℝ) (l : (26659/100000) ≤ t) (h : t ≤ 1) : clipL1RD1.OK t := by
  have zr : Arc.root (22500439/25000000) ≤ (948693/1000000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (22500439/25000000) ^2=(22500439/25000000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL1RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL1RD1 (L:=(4/15))
    · norm_num [clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL1RD1 (L:=(4/15))
    · norm_num [clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL1RD1

theorem joinL1RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL1.At false true t := by
  obtain ⟨z,s,_⟩ := seamL1RD
  rcases le_total t z with uz|lz
  · refine bookL1.join 1 (certifyL1RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inl ?_⟩⟩
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1RD0, bookL1, rowL1]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · left;norm_num [Layout.Loss,Patch.loss,clipL1RD0,bookL1,rowL1,signedX,signedY,signCoord]
    · norm_num [clipL1RD0,bookL1,signCoord]
    · norm_num [clipL1RD0,bookL1,signCoord]
  refine bookL1.join 2 (certifyL1RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
    refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inl ?_⟩⟩
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1RD1, bookL1, rowL1]
      rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
      ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipL1RD1,bookL1,rowL1,signedX,signedY,signCoord]
  · norm_num [clipL1RD1,bookL1,signCoord]
  · norm_num [clipL1RD1,bookL1,signCoord]

def clipL1LU0 : Patch := ⟨(2/5),(-7/100),(5/4),(-5/4),0,(4/15),(979/12500),((Arc.root (24/25))/(2500/979)),0,0⟩
theorem seamL1LU : ∃ t, Arc.Seam clipL1LU0 (67934173/25000000) (102580143/50000000) (3351/10000) (33511/100000) t ∧
    Tied bookL1.p (-67934173/25000000) (102580143/50000000) 3 0 := by
  have c : Arc.CutOK clipL1LU0 (67934173/25000000) (102580143/50000000) (3351/10000) (33511/100000) (425609/125000) := by
    have zr : Arc.root (24/25) ≤ (244949/250000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL1LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL1,Fin.forall_fin_succ]⟩
#print axioms seamL1LU
theorem certifyL1LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (33511/100000)) : clipL1LU0.OK t := by
  have zr : Arc.root (24/25) ≤ (244949/250000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (24/25) ^2=(24/25) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL1LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL1LU0 (L:=(4/15))
    · norm_num [clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL1LU0 (L:=(8167005309133/27807467802500))
    · norm_num [clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL1LU0

def clipL1LU1 : Patch := ⟨(-41/100),(7/4),(5/4),(-5/4),0,(4/15),(979/12500),((Arc.root (24/25))/(2500/979)),0,0⟩
theorem certifyL1LU1 (t : ℝ) (l : (3351/10000) ≤ t) (h : t ≤ (1633/2000)) : clipL1LU1.OK t := by
  have zr : Arc.root (24/25) ≤ (244949/250000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (24/25) ^2=(24/25) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL1LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL1LU1 (L:=(2041706646947/6951825062500))
    · norm_num [clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL1LU1 (L:=(815836148611/2083340312500))
    · norm_num [clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL1LU1

def clipL1LU2 : Patch := ⟨(-41/100),(7/4),1,0,0,(979/2500),0,0,0,0⟩
theorem certifyL1LU2 (t : ℝ) (l : (81649/100000) ≤ t) (h : t ≤ 1) : clipL1LU2.OK t := by
  apply Arc.certified clipL1LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL1LU2

theorem joinL1LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL1.At true false t := by
  obtain ⟨z,s,_⟩ := seamL1LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL1LU1 (a:=(81649/100000)) (b:=(1633/2000)) (by norm_num)
    (by norm_num [clipL1LU1,Patch.loss,X,Y]) (by norm_num [clipL1LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL1.join 3 (certifyL1LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL1LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1LU0, bookL1, rowL1]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL1LU0,bookL1,rowL1,signedX,signedY,signCoord]
      ring
    · norm_num [clipL1LU0,bookL1,signCoord]
    · norm_num [clipL1LU0,bookL1,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL1.join 0 (certifyL1LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL1LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1LU1, bookL1, rowL1]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL1LU1,bookL1,rowL1,signedX,signedY,signCoord]
      ring
    · norm_num [clipL1LU1,bookL1,signCoord]
    · norm_num [clipL1LU1,bookL1,signCoord]
  refine bookL1.join 0 (certifyL1LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL1, rowL1, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1LU2, bookL1, rowL1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL1LU2,bookL1,rowL1,signedX,signedY,signCoord]
  · norm_num [clipL1LU2,bookL1,signCoord]
  · norm_num [clipL1LU2,bookL1,signCoord]

def clipL1LD0 : Patch := ⟨(2/5),(7/100),(5/4),(-5/4),0,(4/15),0,0,0,0⟩
theorem seamL1LD : ∃ t, Arc.Seam clipL1LD0 (34533969/12500000) (31696533/12500000) (19467/50000) (7787/20000) t ∧
    Tied bookL1.p (-34533969/12500000) (-31696533/12500000) 3 2 := by
  have c : Arc.CutOK clipL1LD0 (34533969/12500000) (31696533/12500000) (19467/50000) (7787/20000) (3749999/1000000) := by
    norm_num [Arc.CutOK,clipL1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL1LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL1,Fin.forall_fin_succ]⟩
#print axioms seamL1LD
theorem certifyL1LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (7787/20000)) : clipL1LD0.OK t := by
  apply Arc.certified clipL1LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL1LD0

def clipL1LD1 : Patch := ⟨(-61/100),2,(5/4),(-5/4),0,(4/15),0,0,0,0⟩
theorem certifyL1LD1 (t : ℝ) (l : (19467/50000) ≤ t) (h : t ≤ (1633/2000)) : clipL1LD1.OK t := by
  apply Arc.certified clipL1LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL1LD1

def clipL1LD2 : Patch := ⟨(-61/100),2,1,0,0,(4/15),0,0,0,0⟩
theorem certifyL1LD2 (t : ℝ) (l : (81649/100000) ≤ t) (h : t ≤ 1) : clipL1LD2.OK t := by
  apply Arc.certified clipL1LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL1LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL1LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL1LD2

theorem joinL1LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL1.At true true t := by
  obtain ⟨z,s,_⟩ := seamL1LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL1LD1 (a:=(81649/100000)) (b:=(1633/2000)) (by norm_num)
    (by norm_num [clipL1LD1,Patch.loss,X,Y]) (by norm_num [clipL1LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL1.join 3 (certifyL1LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
      all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1LD0, bookL1, rowL1,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL1LD0,bookL1,rowL1,signedX,signedY,signCoord]
      ring
    · norm_num [clipL1LD0,bookL1,signCoord]
    · norm_num [clipL1LD0,bookL1,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL1.join 2 (certifyL1LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
      all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1LD1, bookL1, rowL1,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL1LD1,bookL1,rowL1,signedX,signedY,signCoord]
      ring
    · norm_num [clipL1LD1,bookL1,signCoord]
    · norm_num [clipL1LD1,bookL1,signCoord]
  refine bookL1.join 2 (certifyL1LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · simp only [Layout.Allowed,bookL1, rowL1, Bool.false_eq_true, ite_false]
    refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
    all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL1LD2, bookL1, rowL1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL1LD2,bookL1,rowL1,signedX,signedY,signCoord]
  · norm_num [clipL1LD2,bookL1,signCoord]
  · norm_num [clipL1LD2,bookL1,signCoord]
theorem raysL1 : bookL1.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL1RU t lo hi
  · exact joinL1RD t lo hi
  · exact joinL1LU t lo hi
  exact joinL1LD t lo hi
#print axioms raysL1
end
end Piercing.Simplified

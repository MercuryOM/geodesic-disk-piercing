import ArcRoot
import NearF
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookF : Layout := ⟨rowF,![((-47/200),(431/200)),((321/250),(39/250)),((77/250),(-731/250)),((-803/1000),(7/1000))],3,1,1⟩
theorem edgesF : AllEdges bookF.R bookF.p := by
  apply six
  · norm_num [Side,bookF];exact nearF_01
  · norm_num [Side,bookF];exact nearF_02
  · norm_num [Side,bookF];exact nearF_30
  · norm_num [Side,bookF];exact nearF_12
  · norm_num [Side,bookF];exact nearF_13
  · norm_num [Side,bookF];exact nearF_23

def clipFRU0 : Patch := ⟨(321/250),(39/250),1,0,0,(1/16),(-1/4),0,(131/900),(4/63)⟩
theorem seamFRU : ∃ t, Arc.Seam clipFRU0 (4911923191/1000000000) (4489414871/1000000000) (19407/50000) (7763/20000) t ∧
    Tied bookF.p (4911923191/1000000000) (4489414871/1000000000) 1 0 := by
  have c : Arc.CutOK clipFRU0 (4911923191/1000000000) (4489414871/1000000000) (19407/50000) (7763/20000) (6654459/1000000) := by
    norm_num [Arc.CutOK,clipFRU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipFRU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookF,Fin.forall_fin_succ]⟩
#print axioms seamFRU
theorem certifyFRU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (7763/20000)) : clipFRU0.OK t := by
  apply Arc.certified clipFRU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFRU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFRU0

def clipFRU1 : Patch := ⟨(-47/200),(431/200),1,0,0,(1/16),(-1/4),0,(131/900),(4/63)⟩
theorem certifyFRU1 (t : ℝ) (l : (19407/50000) ≤ t) (h : t ≤ 1) : clipFRU1.OK t := by
  apply Arc.certified clipFRU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFRU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFRU1

theorem joinFRU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookF.At false false t := by
  obtain ⟨z,s,_⟩ := seamFRU
  rcases le_total t z with uz|lz
  · refine bookF.join 1 (certifyFRU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFRU0, bookF, rowF]
      ring_nf
    · left;norm_num [Layout.Loss,Patch.loss,clipFRU0,bookF,rowF,signedX,signedY,signCoord]
    · norm_num [clipFRU0,bookF,signCoord]
    · norm_num [clipFRU0,bookF,signCoord]
  refine bookF.join 0 (certifyFRU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFRU1, bookF, rowF]
    ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipFRU1,bookF,rowF,signedX,signedY,signCoord]
  · norm_num [clipFRU1,bookF,signCoord]
  · norm_num [clipFRU1,bookF,signCoord]

def clipFRD0 : Patch := ⟨(321/250),(-39/250),1,0,0,(1/16),(-1/4),0,(131/900),(4/63)⟩
theorem seamFRD : ∃ t, Arc.Seam clipFRD0 (280109069/50000000) (363374717/125000000) (61/250) (24401/100000) t ∧
    Tied bookF.p (280109069/50000000) (-363374717/125000000) 1 2 := by
  have c : Arc.CutOK clipFRD0 (280109069/50000000) (363374717/125000000) (61/250) (24401/100000) (6311503/1000000) := by
    norm_num [Arc.CutOK,clipFRD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipFRD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookF,Fin.forall_fin_succ]⟩
#print axioms seamFRD
theorem certifyFRD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (24401/100000)) : clipFRD0.OK t := by
  apply Arc.certified clipFRD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFRD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFRD0

def clipFRD1 : Patch := ⟨(77/250),(731/250),1,0,0,(1/16),(-1/4),0,(131/900),(4/63)⟩
theorem certifyFRD1 (t : ℝ) (l : (61/250) ≤ t) (h : t ≤ 1) : clipFRD1.OK t := by
  apply Arc.certified clipFRD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFRD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFRD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFRD1

theorem joinFRD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookF.At false true t := by
  obtain ⟨z,s,_⟩ := seamFRD
  rcases le_total t z with uz|lz
  · refine bookF.join 1 (certifyFRD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFRD0, bookF, rowF]
      ring_nf
    · left;norm_num [Layout.Loss,Patch.loss,clipFRD0,bookF,rowF,signedX,signedY,signCoord]
    · norm_num [clipFRD0,bookF,signCoord]
    · norm_num [clipFRD0,bookF,signCoord]
  refine bookF.join 2 (certifyFRD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFRD1, bookF, rowF]
    ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipFRD1,bookF,rowF,signedX,signedY,signCoord]
  · norm_num [clipFRD1,bookF,signCoord]
  · norm_num [clipFRD1,bookF,signCoord]

def clipFLU0 : Patch := ⟨(803/1000),(7/1000),(2093/1000),(-500227/250000),(152789/250000),(1/16),(1/3),0,(-229/1575),(4/63)⟩
theorem seamFLU : ∃ t, Arc.Seam clipFLU0 (299999907/100000000) (86852781/50000000) (26861/100000) (13431/50000) t ∧
    Tied bookF.p (-299999907/100000000) (86852781/50000000) 3 0 := by
  have c : Arc.CutOK clipFLU0 (299999907/100000000) (86852781/50000000) (26861/100000) (13431/50000) (693321/200000) := by
    norm_num [Arc.CutOK,clipFLU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipFLU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookF,Fin.forall_fin_succ]⟩
#print axioms seamFLU
theorem certifyFLU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (13431/50000)) : clipFLU0.OK t := by
  apply Arc.certified clipFLU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFLU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFLU0

def clipFLU1 : Patch := ⟨(47/200),(431/200),(2093/1000),(-500227/250000),(152789/250000),(1/16),(1/3),0,(-229/1575),(4/63)⟩
theorem certifyFLU1 (t : ℝ) (l : (26861/100000) ≤ t) (h : t ≤ (37907/100000)) : clipFLU1.OK t := by
  apply Arc.certified clipFLU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFLU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFLU1

def clipFLU2 : Patch := ⟨(47/200),(431/200),1,0,0,(1/16),(1/3),0,(-229/1575),(4/63)⟩
theorem certifyFLU2 (t : ℝ) (l : (18953/50000) ≤ t) (h : t ≤ 1) : clipFLU2.OK t := by
  apply Arc.certified clipFLU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFLU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFLU2

theorem joinFLU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookF.At true false t := by
  obtain ⟨z,s,_⟩ := seamFLU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipFLU1 (a:=(18953/50000)) (b:=(37907/100000)) (by norm_num)
    (by norm_num [clipFLU1,Patch.loss,X,Y]) (by norm_num [clipFLU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookF.join 3 (certifyFLU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFLU0, bookF, rowF]
      ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipFLU0,bookF,rowF,signedX,signedY,signCoord]
      ring
    · norm_num [clipFLU0,bookF,signCoord]
    · norm_num [clipFLU0,bookF,signCoord]
  rcases le_total t w with uw|lw
  · refine bookF.join 0 (certifyFLU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFLU1, bookF, rowF]
      ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipFLU1,bookF,rowF,signedX,signedY,signCoord]
      ring
    · norm_num [clipFLU1,bookF,signCoord]
    · norm_num [clipFLU1,bookF,signCoord]
  refine bookF.join 0 (certifyFLU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFLU2, bookF, rowF]
    ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipFLU2,bookF,rowF,signedX,signedY,signCoord]
  · norm_num [clipFLU2,bookF,signCoord]
  · norm_num [clipFLU2,bookF,signCoord]

def clipFLD0 : Patch := ⟨(803/1000),(-7/1000),(2093/1000),(-500227/250000),0,(1/16),(1/3),0,(-229/1575),(4/63)⟩
theorem seamFLD : ∃ t, Arc.Seam clipFLD0 (2999999169/1000000000) (2501838989/1000000000) (1449/4000) (18113/50000) t ∧
    Tied bookF.p (-2999999169/1000000000) (-2501838989/1000000000) 3 2 := by
  have c : Arc.CutOK clipFLD0 (2999999169/1000000000) (2501838989/1000000000) (1449/4000) (18113/50000) (3906301/1000000) := by
    norm_num [Arc.CutOK,clipFLD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipFLD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookF,Fin.forall_fin_succ]⟩
#print axioms seamFLD
theorem certifyFLD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (18113/50000)) : clipFLD0.OK t := by
  apply Arc.certified clipFLD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFLD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFLD0

def clipFLD1 : Patch := ⟨(-77/250),(731/250),(2093/1000),(-500227/250000),0,(1/16),(1/3),0,(-229/1575),(4/63)⟩
theorem certifyFLD1 (t : ℝ) (l : (1449/4000) ≤ t) (h : t ≤ (13543/25000)) : clipFLD1.OK t := by
  apply Arc.certified clipFLD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFLD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFLD1

def clipFLD2 : Patch := ⟨(-77/250),(731/250),1,0,0,(1/16),(1/3),0,(-229/1575),(4/63)⟩
theorem certifyFLD2 (t : ℝ) (l : (54171/100000) ≤ t) (h : t ≤ 1) : clipFLD2.OK t := by
  apply Arc.certified clipFLD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipFLD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipFLD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyFLD2

theorem joinFLD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookF.At true true t := by
  obtain ⟨z,s,_⟩ := seamFLD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipFLD1 (a:=(54171/100000)) (b:=(13543/25000)) (by norm_num)
    (by norm_num [clipFLD1,Patch.loss,X,Y]) (by norm_num [clipFLD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookF.join 3 (certifyFLD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFLD0, bookF, rowF]
      ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipFLD0,bookF,rowF,signedX,signedY,signCoord]
      ring
    · norm_num [clipFLD0,bookF,signCoord]
    · norm_num [clipFLD0,bookF,signCoord]
  rcases le_total t w with uw|lw
  · refine bookF.join 2 (certifyFLD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFLD1, bookF, rowF]
      ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipFLD1,bookF,rowF,signedX,signedY,signCoord]
      ring
    · norm_num [clipFLD1,bookF,signCoord]
    · norm_num [clipFLD1,bookF,signCoord]
  refine bookF.join 2 (certifyFLD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipFLD2, bookF, rowF]
    ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipFLD2,bookF,rowF,signedX,signedY,signCoord]
  · norm_num [clipFLD2,bookF,signCoord]
  · norm_num [clipFLD2,bookF,signCoord]
theorem raysF : bookF.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinFRU t lo hi
  · exact joinFRD t lo hi
  · exact joinFLU t lo hi
  exact joinFLD t lo hi
#print axioms raysF
end
end Piercing.Simplified

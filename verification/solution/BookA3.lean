import ArcRoot
import NearA3
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookA3 : Layout := ⟨rowA3,![((9/50),(209/100)),((36/25),(1/100)),((19/100),(-12/5)),((-2/5),(-1/20))],4,1,1⟩
theorem edgesA3 : AllEdges bookA3.R bookA3.p := by
  apply six
  · norm_num [Side,bookA3];exact nearA3_01
  · norm_num [Side,bookA3];exact nearA3_02
  · norm_num [Side,bookA3];exact nearA3_30
  · norm_num [Side,bookA3];exact nearA3_12
  · norm_num [Side,bookA3];exact nearA3_13
  · norm_num [Side,bookA3];exact nearA3_23

def clipA3RU0 : Patch := ⟨(36/25),(1/100),1,0,0,(1/4),0,0,0,0⟩
theorem seamA3RU : ∃ t, Arc.Seam clipA3RU0 (7872023/2500000) (49335573/20000000) (17253/50000) (34507/100000) t ∧
    Tied bookA3.p (7872023/2500000) (49335573/20000000) 1 0 := by
  have c : Arc.CutOK clipA3RU0 (7872023/2500000) (49335573/20000000) (17253/50000) (34507/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA3RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA3,Fin.forall_fin_succ]⟩
#print axioms seamA3RU
theorem certifyA3RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (34507/100000)) : clipA3RU0.OK t := by
  apply Arc.certified clipA3RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3RU0

def clipA3RU1 : Patch := ⟨(9/50),(209/100),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA3RU1 (t : ℝ) (l : (17253/50000) ≤ t) (h : t ≤ 1) : clipA3RU1.OK t := by
  apply Arc.certified clipA3RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3RU1

theorem joinA3RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA3.At false false t := by
  obtain ⟨z,s,_⟩ := seamA3RU
  rcases le_total t z with uz|lz
  · refine bookA3.join 1 (certifyA3RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3RU0, bookA3, rowA3,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA3RU0,bookA3,rowA3,signedX,signedY,signCoord]
    · norm_num [clipA3RU0,bookA3,signCoord]
    · norm_num [clipA3RU0,bookA3,signCoord]
  refine bookA3.join 0 (certifyA3RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3RU1, bookA3, rowA3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA3RU1,bookA3,rowA3,signedX,signedY,signCoord]
  · norm_num [clipA3RU1,bookA3,signCoord]
  · norm_num [clipA3RU1,bookA3,signCoord]

def clipA3RD0 : Patch := ⟨(36/25),(-1/100),1,0,0,(1/4),0,0,0,0⟩
theorem seamA3RD : ∃ t, Arc.Seam clipA3RD0 (636521861/200000000) (3876821/1600000) (16867/50000) (6747/20000) t ∧
    Tied bookA3.p (636521861/200000000) (-3876821/1600000) 1 2 := by
  have c : Arc.CutOK clipA3RD0 (636521861/200000000) (3876821/1600000) (16867/50000) (6747/20000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA3RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA3,Fin.forall_fin_succ]⟩
#print axioms seamA3RD
theorem certifyA3RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (6747/20000)) : clipA3RD0.OK t := by
  apply Arc.certified clipA3RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3RD0

def clipA3RD1 : Patch := ⟨(19/100),(12/5),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA3RD1 (t : ℝ) (l : (16867/50000) ≤ t) (h : t ≤ 1) : clipA3RD1.OK t := by
  apply Arc.certified clipA3RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3RD1

theorem joinA3RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA3.At false true t := by
  obtain ⟨z,s,_⟩ := seamA3RD
  rcases le_total t z with uz|lz
  · refine bookA3.join 1 (certifyA3RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3RD0, bookA3, rowA3,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA3RD0,bookA3,rowA3,signedX,signedY,signCoord]
    · norm_num [clipA3RD0,bookA3,signCoord]
    · norm_num [clipA3RD0,bookA3,signCoord]
  refine bookA3.join 2 (certifyA3RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3RD1, bookA3, rowA3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA3RD1,bookA3,rowA3,signedX,signedY,signCoord]
  · norm_num [clipA3RD1,bookA3,signCoord]
  · norm_num [clipA3RD1,bookA3,signCoord]

def clipA3LU0 : Patch := ⟨(2/5),(-1/20),(5/2),(-5/2),0,(1/4),0,0,0,0⟩
theorem seamA3LU : ∃ t, Arc.Seam clipA3LU0 (43736193/12500000) (24231071/12500000) (517/2000) (25851/100000) t ∧
    Tied bookA3.p (-43736193/12500000) (24231071/12500000) 3 0 := by
  have c : Arc.CutOK clipA3LU0 (43736193/12500000) (24231071/12500000) (517/2000) (25851/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA3LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA3,Fin.forall_fin_succ]⟩
#print axioms seamA3LU
theorem certifyA3LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (25851/100000)) : clipA3LU0.OK t := by
  apply Arc.certified clipA3LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3LU0

def clipA3LU1 : Patch := ⟨(-9/50),(209/100),(5/2),(-5/2),0,(1/4),0,0,0,0⟩
theorem certifyA3LU1 (t : ℝ) (l : (517/2000) ≤ t) (h : t ≤ (50001/100000)) : clipA3LU1.OK t := by
  apply Arc.certified clipA3LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3LU1

def clipA3LU2 : Patch := ⟨(-9/50),(209/100),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA3LU2 (t : ℝ) (l : (1/2) ≤ t) (h : t ≤ 1) : clipA3LU2.OK t := by
  apply Arc.certified clipA3LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3LU2

theorem joinA3LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA3.At true false t := by
  obtain ⟨z,s,_⟩ := seamA3LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA3LU1 (a:=(1/2)) (b:=(50001/100000)) (by norm_num)
    (by norm_num [clipA3LU1,Patch.loss,X,Y]) (by norm_num [clipA3LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA3.join 3 (certifyA3LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3LU0, bookA3, rowA3,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA3LU0,bookA3,rowA3,signedX,signedY,signCoord]
      ring
    · norm_num [clipA3LU0,bookA3,signCoord]
    · norm_num [clipA3LU0,bookA3,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA3.join 0 (certifyA3LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3LU1, bookA3, rowA3,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA3LU1,bookA3,rowA3,signedX,signedY,signCoord]
      ring
    · norm_num [clipA3LU1,bookA3,signCoord]
    · norm_num [clipA3LU1,bookA3,signCoord]
  refine bookA3.join 0 (certifyA3LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3LU2, bookA3, rowA3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA3LU2,bookA3,rowA3,signedX,signedY,signCoord]
  · norm_num [clipA3LU2,bookA3,signCoord]
  · norm_num [clipA3LU2,bookA3,signCoord]

def clipA3LD0 : Patch := ⟨(2/5),(1/20),(5/2),(-5/2),0,(1/4),0,0,0,0⟩
theorem seamA3LD : ∃ t, Arc.Seam clipA3LD0 (27432271/8000000) (82381787/40000000) (13861/50000) (27723/100000) t ∧
    Tied bookA3.p (-27432271/8000000) (-82381787/40000000) 3 2 := by
  have c : Arc.CutOK clipA3LD0 (27432271/8000000) (82381787/40000000) (13861/50000) (27723/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA3LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA3,Fin.forall_fin_succ]⟩
#print axioms seamA3LD
theorem certifyA3LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (27723/100000)) : clipA3LD0.OK t := by
  apply Arc.certified clipA3LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3LD0

def clipA3LD1 : Patch := ⟨(-19/100),(12/5),(5/2),(-5/2),0,(1/4),0,0,0,0⟩
theorem certifyA3LD1 (t : ℝ) (l : (13861/50000) ≤ t) (h : t ≤ (50001/100000)) : clipA3LD1.OK t := by
  apply Arc.certified clipA3LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3LD1

def clipA3LD2 : Patch := ⟨(-19/100),(12/5),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA3LD2 (t : ℝ) (l : (1/2) ≤ t) (h : t ≤ 1) : clipA3LD2.OK t := by
  apply Arc.certified clipA3LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA3LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA3LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA3LD2

theorem joinA3LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA3.At true true t := by
  obtain ⟨z,s,_⟩ := seamA3LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA3LD1 (a:=(1/2)) (b:=(50001/100000)) (by norm_num)
    (by norm_num [clipA3LD1,Patch.loss,X,Y]) (by norm_num [clipA3LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA3.join 3 (certifyA3LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3LD0, bookA3, rowA3,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA3LD0,bookA3,rowA3,signedX,signedY,signCoord]
      ring
    · norm_num [clipA3LD0,bookA3,signCoord]
    · norm_num [clipA3LD0,bookA3,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA3.join 2 (certifyA3LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3LD1, bookA3, rowA3,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA3LD1,bookA3,rowA3,signedX,signedY,signCoord]
      ring
    · norm_num [clipA3LD1,bookA3,signCoord]
    · norm_num [clipA3LD1,bookA3,signCoord]
  refine bookA3.join 2 (certifyA3LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA3, rowA3, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA3LD2, bookA3, rowA3,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA3LD2,bookA3,rowA3,signedX,signedY,signCoord]
  · norm_num [clipA3LD2,bookA3,signCoord]
  · norm_num [clipA3LD2,bookA3,signCoord]
theorem raysA3 : bookA3.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinA3RU t lo hi
  · exact joinA3RD t lo hi
  · exact joinA3LU t lo hi
  exact joinA3LD t lo hi
#print axioms raysA3
end
end Piercing.Simplified

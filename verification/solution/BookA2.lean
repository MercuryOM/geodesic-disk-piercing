import ArcRoot
import NearA2
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookA2 : Layout := ⟨rowA2,![((83/250),(953/500)),((699/500),(-27/500)),((67/200),(-869/500)),((-11/20),(1/125))],4,1,1⟩
theorem edgesA2 : AllEdges bookA2.R bookA2.p := by
  apply six
  · norm_num [Side,bookA2];exact nearA2_01
  · norm_num [Side,bookA2];exact nearA2_02
  · norm_num [Side,bookA2];exact nearA2_30
  · norm_num [Side,bookA2];exact nearA2_12
  · norm_num [Side,bookA2];exact nearA2_13
  · norm_num [Side,bookA2];exact nearA2_23

def clipA2RU0 : Patch := ⟨(699/500),(-27/500),1,0,0,(1/4),0,0,0,0⟩
theorem seamA2RU : ∃ t, Arc.Seam clipA2RU0 (165253777/50000000) (2253102309/1000000000) (15421/50000) (30843/100000) t ∧
    Tied bookA2.p (165253777/50000000) (2253102309/1000000000) 1 0 := by
  have c : Arc.CutOK clipA2RU0 (165253777/50000000) (2253102309/1000000000) (15421/50000) (30843/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA2RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA2,Fin.forall_fin_succ]⟩
#print axioms seamA2RU
theorem certifyA2RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (30843/100000)) : clipA2RU0.OK t := by
  apply Arc.certified clipA2RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2RU0

def clipA2RU1 : Patch := ⟨(83/250),(953/500),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA2RU1 (t : ℝ) (l : (15421/50000) ≤ t) (h : t ≤ 1) : clipA2RU1.OK t := by
  apply Arc.certified clipA2RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2RU1

theorem joinA2RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA2.At false false t := by
  obtain ⟨z,s,_⟩ := seamA2RU
  rcases le_total t z with uz|lz
  · refine bookA2.join 1 (certifyA2RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2RU0, bookA2, rowA2,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA2RU0,bookA2,rowA2,signedX,signedY,signCoord]
    · norm_num [clipA2RU0,bookA2,signCoord]
    · norm_num [clipA2RU0,bookA2,signCoord]
  refine bookA2.join 0 (certifyA2RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2RU1, bookA2, rowA2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA2RU1,bookA2,rowA2,signedX,signedY,signCoord]
  · norm_num [clipA2RU1,bookA2,signCoord]
  · norm_num [clipA2RU1,bookA2,signCoord]

def clipA2RD0 : Patch := ⟨(699/500),(27/500),1,0,0,(1/4),0,0,0,0⟩
theorem seamA2RD : ∃ t, Arc.Seam clipA2RD0 (803927999/250000000) (2378905197/1000000000) (4121/12500) (32969/100000) t ∧
    Tied bookA2.p (803927999/250000000) (-2378905197/1000000000) 1 2 := by
  have c : Arc.CutOK clipA2RD0 (803927999/250000000) (2378905197/1000000000) (4121/12500) (32969/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA2RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA2,Fin.forall_fin_succ]⟩
#print axioms seamA2RD
theorem certifyA2RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (32969/100000)) : clipA2RD0.OK t := by
  apply Arc.certified clipA2RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2RD0

def clipA2RD1 : Patch := ⟨(67/200),(869/500),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA2RD1 (t : ℝ) (l : (4121/12500) ≤ t) (h : t ≤ 1) : clipA2RD1.OK t := by
  apply Arc.certified clipA2RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2RD1

theorem joinA2RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA2.At false true t := by
  obtain ⟨z,s,_⟩ := seamA2RD
  rcases le_total t z with uz|lz
  · refine bookA2.join 1 (certifyA2RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2RD0, bookA2, rowA2,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA2RD0,bookA2,rowA2,signedX,signedY,signCoord]
    · norm_num [clipA2RD0,bookA2,signCoord]
    · norm_num [clipA2RD0,bookA2,signCoord]
  refine bookA2.join 2 (certifyA2RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2RD1, bookA2, rowA2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA2RD1,bookA2,rowA2,signedX,signedY,signCoord]
  · norm_num [clipA2RD1,bookA2,signCoord]
  · norm_num [clipA2RD1,bookA2,signCoord]

def clipA2LU0 : Patch := ⟨(11/20),(1/125),2,(-2),0,(1/4),0,0,0,0⟩
theorem seamA2LU : ∃ t, Arc.Seam clipA2LU0 (3203672867/1000000000) (2395093503/1000000000) (1039/3125) (33249/100000) t ∧
    Tied bookA2.p (-3203672867/1000000000) (2395093503/1000000000) 3 0 := by
  have c : Arc.CutOK clipA2LU0 (3203672867/1000000000) (2395093503/1000000000) (1039/3125) (33249/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA2LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA2,Fin.forall_fin_succ]⟩
#print axioms seamA2LU
theorem certifyA2LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (33249/100000)) : clipA2LU0.OK t := by
  apply Arc.certified clipA2LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2LU0

def clipA2LU1 : Patch := ⟨(-83/250),(953/500),2,(-2),0,(1/4),0,0,0,0⟩
theorem certifyA2LU1 (t : ℝ) (l : (1039/3125) ≤ t) (h : t ≤ (7217/12500)) : clipA2LU1.OK t := by
  apply Arc.certified clipA2LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2LU1

def clipA2LU2 : Patch := ⟨(-83/250),(953/500),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA2LU2 (t : ℝ) (l : (11547/20000) ≤ t) (h : t ≤ 1) : clipA2LU2.OK t := by
  apply Arc.certified clipA2LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2LU2

theorem joinA2LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA2.At true false t := by
  obtain ⟨z,s,_⟩ := seamA2LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA2LU1 (a:=(11547/20000)) (b:=(7217/12500)) (by norm_num)
    (by norm_num [clipA2LU1,Patch.loss,X,Y]) (by norm_num [clipA2LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA2.join 3 (certifyA2LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2LU0, bookA2, rowA2,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA2LU0,bookA2,rowA2,signedX,signedY,signCoord]
      ring
    · norm_num [clipA2LU0,bookA2,signCoord]
    · norm_num [clipA2LU0,bookA2,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA2.join 0 (certifyA2LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2LU1, bookA2, rowA2,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA2LU1,bookA2,rowA2,signedX,signedY,signCoord]
      ring
    · norm_num [clipA2LU1,bookA2,signCoord]
    · norm_num [clipA2LU1,bookA2,signCoord]
  refine bookA2.join 0 (certifyA2LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2LU2, bookA2, rowA2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA2LU2,bookA2,rowA2,signedX,signedY,signCoord]
  · norm_num [clipA2LU2,bookA2,signCoord]
  · norm_num [clipA2LU2,bookA2,signCoord]

def clipA2LD0 : Patch := ⟨(11/20),(-1/125),2,(-2),0,(1/4),0,0,0,0⟩
theorem seamA2LD : ∃ t, Arc.Seam clipA2LD0 (3182238301/1000000000) (969400549/400000000) (16871/50000) (33743/100000) t ∧
    Tied bookA2.p (-3182238301/1000000000) (-969400549/400000000) 3 2 := by
  have c : Arc.CutOK clipA2LD0 (3182238301/1000000000) (969400549/400000000) (16871/50000) (33743/100000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA2LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA2,Fin.forall_fin_succ]⟩
#print axioms seamA2LD
theorem certifyA2LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (33743/100000)) : clipA2LD0.OK t := by
  apply Arc.certified clipA2LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2LD0

def clipA2LD1 : Patch := ⟨(-67/200),(869/500),2,(-2),0,(1/4),0,0,0,0⟩
theorem certifyA2LD1 (t : ℝ) (l : (16871/50000) ≤ t) (h : t ≤ (7217/12500)) : clipA2LD1.OK t := by
  apply Arc.certified clipA2LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2LD1

def clipA2LD2 : Patch := ⟨(-67/200),(869/500),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA2LD2 (t : ℝ) (l : (11547/20000) ≤ t) (h : t ≤ 1) : clipA2LD2.OK t := by
  apply Arc.certified clipA2LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA2LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA2LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA2LD2

theorem joinA2LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA2.At true true t := by
  obtain ⟨z,s,_⟩ := seamA2LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA2LD1 (a:=(11547/20000)) (b:=(7217/12500)) (by norm_num)
    (by norm_num [clipA2LD1,Patch.loss,X,Y]) (by norm_num [clipA2LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA2.join 3 (certifyA2LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2LD0, bookA2, rowA2,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA2LD0,bookA2,rowA2,signedX,signedY,signCoord]
      ring
    · norm_num [clipA2LD0,bookA2,signCoord]
    · norm_num [clipA2LD0,bookA2,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA2.join 2 (certifyA2LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2LD1, bookA2, rowA2,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA2LD1,bookA2,rowA2,signedX,signedY,signCoord]
      ring
    · norm_num [clipA2LD1,bookA2,signCoord]
    · norm_num [clipA2LD1,bookA2,signCoord]
  refine bookA2.join 2 (certifyA2LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA2, rowA2, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA2LD2, bookA2, rowA2,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA2LD2,bookA2,rowA2,signedX,signedY,signCoord]
  · norm_num [clipA2LD2,bookA2,signCoord]
  · norm_num [clipA2LD2,bookA2,signCoord]
theorem raysA2 : bookA2.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinA2RU t lo hi
  · exact joinA2RD t lo hi
  · exact joinA2LU t lo hi
  exact joinA2LD t lo hi
#print axioms raysA2
end
end Piercing.Simplified

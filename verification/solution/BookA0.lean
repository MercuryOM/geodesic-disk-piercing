import ArcRoot
import NearA0
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookA0 : Layout := ⟨rowA0,![((7/20),(48/25)),((31/20),(1/100)),((37/100),(-183/100)),((-19/50),(-1/100))],(16/5),1,1⟩
theorem edgesA0 : AllEdges bookA0.R bookA0.p := by
  apply six
  · norm_num [Side,bookA0];exact nearA0_01
  · norm_num [Side,bookA0];exact nearA0_02
  · norm_num [Side,bookA0];exact nearA0_30
  · norm_num [Side,bookA0];exact nearA0_12
  · norm_num [Side,bookA0];exact nearA0_13
  · norm_num [Side,bookA0];exact nearA0_23

def clipA0RU0 : Patch := ⟨(31/20),(1/100),1,0,0,(5/16),0,0,0,0⟩
theorem seamA0RU : ∃ t, Arc.Seam clipA0RU0 (126544013/50000000) (2447779/1250000) (34169/100000) (3417/10000) t ∧
    Tied bookA0.p (126544013/50000000) (2447779/1250000) 1 0 := by
  have c : Arc.CutOK clipA0RU0 (126544013/50000000) (2447779/1250000) (34169/100000) (3417/10000) (1599999/500000) := by
    norm_num [Arc.CutOK,clipA0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA0RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA0,Fin.forall_fin_succ]⟩
#print axioms seamA0RU
theorem certifyA0RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (3417/10000)) : clipA0RU0.OK t := by
  apply Arc.certified clipA0RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0RU0

def clipA0RU1 : Patch := ⟨(7/20),(48/25),1,0,0,(5/16),0,0,0,0⟩
theorem certifyA0RU1 (t : ℝ) (l : (34169/100000) ≤ t) (h : t ≤ 1) : clipA0RU1.OK t := by
  apply Arc.certified clipA0RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0RU1

theorem joinA0RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA0.At false false t := by
  obtain ⟨z,s,_⟩ := seamA0RU
  rcases le_total t z with uz|lz
  · refine bookA0.join 1 (certifyA0RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0RU0, bookA0, rowA0,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA0RU0,bookA0,rowA0,signedX,signedY,signCoord]
    · norm_num [clipA0RU0,bookA0,signCoord]
    · norm_num [clipA0RU0,bookA0,signCoord]
  refine bookA0.join 0 (certifyA0RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0RU1, bookA0, rowA0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA0RU1,bookA0,rowA0,signedX,signedY,signCoord]
  · norm_num [clipA0RU1,bookA0,signCoord]
  · norm_num [clipA0RU1,bookA0,signCoord]

def clipA0RD0 : Patch := ⟨(31/20),(-1/100),1,0,0,(5/16),0,0,0,0⟩
theorem seamA0RD : ∃ t, Arc.Seam clipA0RD0 (7974463/3125000) (24135579/12500000) (33569/100000) (3357/10000) t ∧
    Tied bookA0.p (7974463/3125000) (-24135579/12500000) 1 2 := by
  have c : Arc.CutOK clipA0RD0 (7974463/3125000) (24135579/12500000) (33569/100000) (3357/10000) (3199999/1000000) := by
    norm_num [Arc.CutOK,clipA0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA0RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA0,Fin.forall_fin_succ]⟩
#print axioms seamA0RD
theorem certifyA0RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (3357/10000)) : clipA0RD0.OK t := by
  apply Arc.certified clipA0RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0RD0

def clipA0RD1 : Patch := ⟨(37/100),(183/100),1,0,0,(5/16),0,0,0,0⟩
theorem certifyA0RD1 (t : ℝ) (l : (33569/100000) ≤ t) (h : t ≤ 1) : clipA0RD1.OK t := by
  apply Arc.certified clipA0RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0RD1

theorem joinA0RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA0.At false true t := by
  obtain ⟨z,s,_⟩ := seamA0RD
  rcases le_total t z with uz|lz
  · refine bookA0.join 1 (certifyA0RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0RD0, bookA0, rowA0,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA0RD0,bookA0,rowA0,signedX,signedY,signCoord]
    · norm_num [clipA0RD0,bookA0,signCoord]
    · norm_num [clipA0RD0,bookA0,signCoord]
  refine bookA0.join 2 (certifyA0RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0RD1, bookA0, rowA0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA0RD1,bookA0,rowA0,signedX,signedY,signCoord]
  · norm_num [clipA0RD1,bookA0,signCoord]
  · norm_num [clipA0RD1,bookA0,signCoord]

def clipA0LU0 : Patch := ⟨(19/50),(-1/100),(4/3),(-4/3),0,(5/16),0,0,0,0⟩
theorem seamA0LU : ∃ t, Arc.Seam clipA0LU0 (512278171/200000000) (383628531/200000000) (33293/100000) (16647/50000) t ∧
    Tied bookA0.p (-512278171/200000000) (383628531/200000000) 3 0 := by
  have c : Arc.CutOK clipA0LU0 (512278171/200000000) (383628531/200000000) (33293/100000) (16647/50000) (3199999/1000000) := by
    norm_num [Arc.CutOK,clipA0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA0LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA0,Fin.forall_fin_succ]⟩
#print axioms seamA0LU
theorem certifyA0LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (16647/50000)) : clipA0LU0.OK t := by
  apply Arc.certified clipA0LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0LU0

def clipA0LU1 : Patch := ⟨(-7/20),(48/25),(4/3),(-4/3),0,(5/16),0,0,0,0⟩
theorem certifyA0LU1 (t : ℝ) (l : (33293/100000) ≤ t) (h : t ≤ (3873/5000)) : clipA0LU1.OK t := by
  apply Arc.certified clipA0LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0LU1

def clipA0LU2 : Patch := ⟨(-7/20),(48/25),1,0,0,(5/16),0,0,0,0⟩
theorem certifyA0LU2 (t : ℝ) (l : (77459/100000) ≤ t) (h : t ≤ 1) : clipA0LU2.OK t := by
  apply Arc.certified clipA0LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0LU2

theorem joinA0LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA0.At true false t := by
  obtain ⟨z,s,_⟩ := seamA0LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA0LU1 (a:=(77459/100000)) (b:=(3873/5000)) (by norm_num)
    (by norm_num [clipA0LU1,Patch.loss,X,Y]) (by norm_num [clipA0LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA0.join 3 (certifyA0LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0LU0, bookA0, rowA0,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA0LU0,bookA0,rowA0,signedX,signedY,signCoord]
      ring
    · norm_num [clipA0LU0,bookA0,signCoord]
    · norm_num [clipA0LU0,bookA0,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA0.join 0 (certifyA0LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0LU1, bookA0, rowA0,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA0LU1,bookA0,rowA0,signedX,signedY,signCoord]
      ring
    · norm_num [clipA0LU1,bookA0,signCoord]
    · norm_num [clipA0LU1,bookA0,signCoord]
  refine bookA0.join 0 (certifyA0LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0LU2, bookA0, rowA0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA0LU2,bookA0,rowA0,signedX,signedY,signCoord]
  · norm_num [clipA0LU2,bookA0,signCoord]
  · norm_num [clipA0LU2,bookA0,signCoord]

def clipA0LD0 : Patch := ⟨(19/50),(1/100),(4/3),(-4/3),0,(5/16),0,0,0,0⟩
theorem seamA0LD : ∃ t, Arc.Seam clipA0LD0 (31616477/12500000) (1960241/1000000) (17107/50000) (6843/20000) t ∧
    Tied bookA0.p (-31616477/12500000) (-1960241/1000000) 3 2 := by
  have c : Arc.CutOK clipA0LD0 (31616477/12500000) (1960241/1000000) (17107/50000) (6843/20000) (3199999/1000000) := by
    norm_num [Arc.CutOK,clipA0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA0LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA0,Fin.forall_fin_succ]⟩
#print axioms seamA0LD
theorem certifyA0LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (6843/20000)) : clipA0LD0.OK t := by
  apply Arc.certified clipA0LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0LD0

def clipA0LD1 : Patch := ⟨(-37/100),(183/100),(4/3),(-4/3),0,(5/16),0,0,0,0⟩
theorem certifyA0LD1 (t : ℝ) (l : (17107/50000) ≤ t) (h : t ≤ (3873/5000)) : clipA0LD1.OK t := by
  apply Arc.certified clipA0LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0LD1

def clipA0LD2 : Patch := ⟨(-37/100),(183/100),1,0,0,(5/16),0,0,0,0⟩
theorem certifyA0LD2 (t : ℝ) (l : (77459/100000) ≤ t) (h : t ≤ 1) : clipA0LD2.OK t := by
  apply Arc.certified clipA0LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA0LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA0LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA0LD2

theorem joinA0LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA0.At true true t := by
  obtain ⟨z,s,_⟩ := seamA0LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA0LD1 (a:=(77459/100000)) (b:=(3873/5000)) (by norm_num)
    (by norm_num [clipA0LD1,Patch.loss,X,Y]) (by norm_num [clipA0LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA0.join 3 (certifyA0LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0LD0, bookA0, rowA0,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA0LD0,bookA0,rowA0,signedX,signedY,signCoord]
      ring
    · norm_num [clipA0LD0,bookA0,signCoord]
    · norm_num [clipA0LD0,bookA0,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA0.join 2 (certifyA0LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0LD1, bookA0, rowA0,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA0LD1,bookA0,rowA0,signedX,signedY,signCoord]
      ring
    · norm_num [clipA0LD1,bookA0,signCoord]
    · norm_num [clipA0LD1,bookA0,signCoord]
  refine bookA0.join 2 (certifyA0LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA0, rowA0, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA0LD2, bookA0, rowA0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA0LD2,bookA0,rowA0,signedX,signedY,signCoord]
  · norm_num [clipA0LD2,bookA0,signCoord]
  · norm_num [clipA0LD2,bookA0,signCoord]
theorem raysA0 : bookA0.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinA0RU t lo hi
  · exact joinA0RD t lo hi
  · exact joinA0LU t lo hi
  exact joinA0LD t lo hi
#print axioms raysA0
end
end Piercing.Simplified

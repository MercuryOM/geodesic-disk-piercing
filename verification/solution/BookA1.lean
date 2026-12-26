import ArcRoot
import NearA1
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookA1 : Layout := ⟨rowA1,![((191/500),(891/500)),((289/200),(-33/250)),((193/500),(-218/125)),((-53/100),0)],4,1,1⟩
theorem edgesA1 : AllEdges bookA1.R bookA1.p := by
  apply six
  · norm_num [Side,bookA1];exact nearA1_01
  · norm_num [Side,bookA1];exact nearA1_02
  · norm_num [Side,bookA1];exact nearA1_30
  · norm_num [Side,bookA1];exact nearA1_12
  · norm_num [Side,bookA1];exact nearA1_13
  · norm_num [Side,bookA1];exact nearA1_23

def clipA1RU0 : Patch := ⟨(289/200),(-33/250),1,0,0,(1/4),0,0,0,0⟩
theorem seamA1RU : ∃ t, Arc.Seam clipA1RU0 (838404123/250000000) (1090097657/500000000) (29647/100000) (1853/6250) t ∧
    Tied bookA1.p (838404123/250000000) (1090097657/500000000) 1 0 := by
  have c : Arc.CutOK clipA1RU0 (838404123/250000000) (1090097657/500000000) (29647/100000) (1853/6250) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA1RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA1,Fin.forall_fin_succ]⟩
#print axioms seamA1RU
theorem certifyA1RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (1853/6250)) : clipA1RU0.OK t := by
  apply Arc.certified clipA1RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1RU0

def clipA1RU1 : Patch := ⟨(191/500),(891/500),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA1RU1 (t : ℝ) (l : (29647/100000) ≤ t) (h : t ≤ 1) : clipA1RU1.OK t := by
  apply Arc.certified clipA1RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1RU1

theorem joinA1RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA1.At false false t := by
  obtain ⟨z,s,_⟩ := seamA1RU
  rcases le_total t z with uz|lz
  · refine bookA1.join 1 (certifyA1RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1RU0, bookA1, rowA1,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA1RU0,bookA1,rowA1,signedX,signedY,signCoord]
    · norm_num [clipA1RU0,bookA1,signCoord]
    · norm_num [clipA1RU0,bookA1,signCoord]
  refine bookA1.join 0 (certifyA1RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1RU1, bookA1, rowA1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA1RU1,bookA1,rowA1,signedX,signedY,signCoord]
  · norm_num [clipA1RU1,bookA1,signCoord]
  · norm_num [clipA1RU1,bookA1,signCoord]

def clipA1RD0 : Patch := ⟨(289/200),(33/250),1,0,0,(1/4),0,0,0,0⟩
theorem seamA1RD : ∃ t, Arc.Seam clipA1RD0 (397549433/125000000) (1212959149/500000000) (6757/20000) (16893/50000) t ∧
    Tied bookA1.p (397549433/125000000) (-1212959149/500000000) 1 2 := by
  have c : Arc.CutOK clipA1RD0 (397549433/125000000) (1212959149/500000000) (6757/20000) (16893/50000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA1RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA1,Fin.forall_fin_succ]⟩
#print axioms seamA1RD
theorem certifyA1RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (16893/50000)) : clipA1RD0.OK t := by
  apply Arc.certified clipA1RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1RD0

def clipA1RD1 : Patch := ⟨(193/500),(218/125),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA1RD1 (t : ℝ) (l : (6757/20000) ≤ t) (h : t ≤ 1) : clipA1RD1.OK t := by
  apply Arc.certified clipA1RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1RD1

theorem joinA1RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA1.At false true t := by
  obtain ⟨z,s,_⟩ := seamA1RD
  rcases le_total t z with uz|lz
  · refine bookA1.join 1 (certifyA1RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1RD0, bookA1, rowA1,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipA1RD0,bookA1,rowA1,signedX,signedY,signCoord]
    · norm_num [clipA1RD0,bookA1,signCoord]
    · norm_num [clipA1RD0,bookA1,signCoord]
  refine bookA1.join 2 (certifyA1RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1RD1, bookA1, rowA1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA1RD1,bookA1,rowA1,signedX,signedY,signCoord]
  · norm_num [clipA1RD1,bookA1,signCoord]
  · norm_num [clipA1RD1,bookA1,signCoord]

def clipA1LU0 : Patch := ⟨(53/100),0,(5/3),(-5/3),0,(1/4),0,0,0,0⟩
theorem seamA1LU : ∃ t, Arc.Seam clipA1LU0 (1575002323/500000000) (154078221/62500000) (34479/100000) (431/1250) t ∧
    Tied bookA1.p (-1575002323/500000000) (154078221/62500000) 3 0 := by
  have c : Arc.CutOK clipA1LU0 (1575002323/500000000) (154078221/62500000) (34479/100000) (431/1250) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA1LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA1,Fin.forall_fin_succ]⟩
#print axioms seamA1LU
theorem certifyA1LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (431/1250)) : clipA1LU0.OK t := by
  apply Arc.certified clipA1LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1LU0

def clipA1LU1 : Patch := ⟨(-191/500),(891/500),(5/3),(-5/3),0,(1/4),0,0,0,0⟩
theorem certifyA1LU1 (t : ℝ) (l : (34479/100000) ≤ t) (h : t ≤ (32733/50000)) : clipA1LU1.OK t := by
  apply Arc.certified clipA1LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1LU1

def clipA1LU2 : Patch := ⟨(-191/500),(891/500),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA1LU2 (t : ℝ) (l : (13093/20000) ≤ t) (h : t ≤ 1) : clipA1LU2.OK t := by
  apply Arc.certified clipA1LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1LU2

theorem joinA1LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA1.At true false t := by
  obtain ⟨z,s,_⟩ := seamA1LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA1LU1 (a:=(13093/20000)) (b:=(32733/50000)) (by norm_num)
    (by norm_num [clipA1LU1,Patch.loss,X,Y]) (by norm_num [clipA1LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA1.join 3 (certifyA1LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1LU0, bookA1, rowA1,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA1LU0,bookA1,rowA1,signedX,signedY,signCoord]
      ring
    · norm_num [clipA1LU0,bookA1,signCoord]
    · norm_num [clipA1LU0,bookA1,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA1.join 0 (certifyA1LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1LU1, bookA1, rowA1,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA1LU1,bookA1,rowA1,signedX,signedY,signCoord]
      ring
    · norm_num [clipA1LU1,bookA1,signCoord]
    · norm_num [clipA1LU1,bookA1,signCoord]
  refine bookA1.join 0 (certifyA1LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1LU2, bookA1, rowA1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA1LU2,bookA1,rowA1,signedX,signedY,signCoord]
  · norm_num [clipA1LU2,bookA1,signCoord]
  · norm_num [clipA1LU2,bookA1,signCoord]

def clipA1LD0 : Patch := ⟨(53/100),0,(5/3),(-5/3),0,(1/4),0,0,0,0⟩
theorem seamA1LD : ∃ t, Arc.Seam clipA1LD0 (392121593/125000000) (1240906833/500000000) (17387/50000) (1391/4000) t ∧
    Tied bookA1.p (-392121593/125000000) (-1240906833/500000000) 3 2 := by
  have c : Arc.CutOK clipA1LD0 (392121593/125000000) (1240906833/500000000) (17387/50000) (1391/4000) (3999999/1000000) := by
    norm_num [Arc.CutOK,clipA1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipA1LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookA1,Fin.forall_fin_succ]⟩
#print axioms seamA1LD
theorem certifyA1LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (1391/4000)) : clipA1LD0.OK t := by
  apply Arc.certified clipA1LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1LD0

def clipA1LD1 : Patch := ⟨(-193/500),(218/125),(5/3),(-5/3),0,(1/4),0,0,0,0⟩
theorem certifyA1LD1 (t : ℝ) (l : (17387/50000) ≤ t) (h : t ≤ (32733/50000)) : clipA1LD1.OK t := by
  apply Arc.certified clipA1LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1LD1

def clipA1LD2 : Patch := ⟨(-193/500),(218/125),1,0,0,(1/4),0,0,0,0⟩
theorem certifyA1LD2 (t : ℝ) (l : (13093/20000) ≤ t) (h : t ≤ 1) : clipA1LD2.OK t := by
  apply Arc.certified clipA1LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipA1LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipA1LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyA1LD2

theorem joinA1LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookA1.At true true t := by
  obtain ⟨z,s,_⟩ := seamA1LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipA1LD1 (a:=(13093/20000)) (b:=(32733/50000)) (by norm_num)
    (by norm_num [clipA1LD1,Patch.loss,X,Y]) (by norm_num [clipA1LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookA1.join 3 (certifyA1LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1LD0, bookA1, rowA1,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA1LD0,bookA1,rowA1,signedX,signedY,signCoord]
      ring
    · norm_num [clipA1LD0,bookA1,signCoord]
    · norm_num [clipA1LD0,bookA1,signCoord]
  rcases le_total t w with uw|lw
  · refine bookA1.join 2 (certifyA1LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1LD1, bookA1, rowA1,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipA1LD1,bookA1,rowA1,signedX,signedY,signCoord]
      ring
    · norm_num [clipA1LD1,bookA1,signCoord]
    · norm_num [clipA1LD1,bookA1,signCoord]
  refine bookA1.join 2 (certifyA1LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookA1, rowA1, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipA1LD2, bookA1, rowA1,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipA1LD2,bookA1,rowA1,signedX,signedY,signCoord]
  · norm_num [clipA1LD2,bookA1,signCoord]
  · norm_num [clipA1LD2,bookA1,signCoord]
theorem raysA1 : bookA1.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinA1RU t lo hi
  · exact joinA1RD t lo hi
  · exact joinA1LU t lo hi
  exact joinA1LD t lo hi
#print axioms raysA1
end
end Piercing.Simplified

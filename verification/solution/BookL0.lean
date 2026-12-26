import ArcRoot
import NearL0
namespace Piercing.Simplified
open Arc
noncomputable section
set_option maxHeartbeats 3000000
def bookL0 : Layout := ⟨rowL0,![((43/100),(167/100)),((77/50),(27/100)),((69/100),(-51/25)),((-39/100),(-2/25))],(25/11),(Arc.root (9879/10000)),(Arc.root (33562023831/40000000000))⟩
theorem edgesL0 : AllEdges bookL0.R bookL0.p := by
  apply six
  · norm_num [Side,bookL0];exact nearL0_01
  · norm_num [Side,bookL0];exact nearL0_02
  · norm_num [Side,bookL0];exact nearL0_30
  · norm_num [Side,bookL0];exact nearL0_12
  · norm_num [Side,bookL0];exact nearL0_13
  · norm_num [Side,bookL0];exact nearL0_23

def clipL0RU0 : Patch := ⟨(77/50),(27/100),1,0,0,(11/25),0,0,0,0⟩
theorem seamL0RU : ∃ t, Arc.Seam clipL0RU0 (4212689/2500000) (76252997/50000000) (9633/25000) (38533/100000) t ∧
    Tied bookL0.p (4212689/2500000) (76252997/50000000) 1 0 := by
  have c : Arc.CutOK clipL0RU0 (4212689/2500000) (76252997/50000000) (9633/25000) (38533/100000) (1136363/500000) := by
    norm_num [Arc.CutOK,clipL0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL0RU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL0,Fin.forall_fin_succ]⟩
#print axioms seamL0RU
theorem certifyL0RU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (38533/100000)) : clipL0RU0.OK t := by
  apply Arc.certified clipL0RU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0RU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL0RU0

def clipL0RU1 : Patch := ⟨(43/100),(167/100),1,0,0,(11/25),0,0,0,0⟩
theorem certifyL0RU1 (t : ℝ) (l : (9633/25000) ≤ t) (h : t ≤ 1) : clipL0RU1.OK t := by
  apply Arc.certified clipL0RU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0RU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL0RU1

theorem joinL0RU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL0.At false false t := by
  obtain ⟨z,s,_⟩ := seamL0RU
  rcases le_total t z with uz|lz
  · refine bookL0.join 1 (certifyL0RU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · unfold Layout.Allowed
      simp only [bookL0, rowL0, Bool.false_eq_true, ite_false]
      left
      norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0RU0, bookL0, rowL0,max_def]
    · left;norm_num [Layout.Loss,Patch.loss,clipL0RU0,bookL0,rowL0,signedX,signedY,signCoord]
    · norm_num [clipL0RU0,bookL0,signCoord]
    · norm_num [clipL0RU0,bookL0,signCoord]
  refine bookL0.join 0 (certifyL0RU1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL0, rowL0, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0RU1, bookL0, rowL0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL0RU1,bookL0,rowL0,signedX,signedY,signCoord]
  · norm_num [clipL0RU1,bookL0,signCoord]
  · norm_num [clipL0RU1,bookL0,signCoord]

def clipL0RD0 : Patch := ⟨(77/50),(-27/100),1,0,0,(4/15),((Arc.root (33562023831/40000000000))/(25/11)),(-882607/5000000),0,0⟩
theorem seamL0RD : ∃ t, Arc.Seam clipL0RD0 (160284661/50000000) (16543027/10000000) (24281/100000) (12141/50000) t ∧
    Tied bookL0.p (160284661/50000000) (-16543027/10000000) 1 2 := by
  have c : Arc.CutOK clipL0RD0 (160284661/50000000) (16543027/10000000) (24281/100000) (12141/50000) (3607379/1000000) := by
    have zr : Arc.root (33562023831/40000000000) ≤ (457999/500000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL0RD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL0,Fin.forall_fin_succ]⟩
#print axioms seamL0RD
theorem certifyL0RD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (12141/50000)) : clipL0RD0.OK t := by
  have zr : Arc.root (33562023831/40000000000) ≤ (457999/500000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (33562023831/40000000000) ^2=(33562023831/40000000000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL0RD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL0RD0 (L:=(5037989/12500000))
    · norm_num [clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL0RD0 (L:=(9173420472214691/33092548512500000))
    · norm_num [clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL0RD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL0RD0

def clipL0RD1 : Patch := ⟨(69/100),(51/25),1,0,0,(4/15),((Arc.root (33562023831/40000000000))/(25/11)),(-882607/5000000),0,0⟩
theorem certifyL0RD1 (t : ℝ) (l : (24281/100000) ≤ t) (h : t ≤ 1) : clipL0RD1.OK t := by
  have zr : Arc.root (33562023831/40000000000) ≤ (457999/500000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (33562023831/40000000000) ^2=(33562023831/40000000000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL0RD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL0RD1 (L:=(36694367852218571/132369587012500000))
    · norm_num [clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL0RD1 (L:=(4/15))
    · norm_num [clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL0RD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL0RD1

theorem joinL0RD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL0.At false true t := by
  obtain ⟨z,s,_⟩ := seamL0RD
  rcases le_total t z with uz|lz
  · refine bookL0.join 1 (certifyL0RD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inl ?_⟩⟩
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0RD0, bookL0, rowL0]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · left;norm_num [Layout.Loss,Patch.loss,clipL0RD0,bookL0,rowL0,signedX,signedY,signCoord]
    · norm_num [clipL0RD0,bookL0,signCoord]
    · norm_num [clipL0RD0,bookL0,signCoord]
  refine bookL0.join 2 (certifyL0RD1 t (s.1.1.trans lz) hi) ?_ ?_ ?_ ?_
  · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
    refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inl ?_⟩⟩
    · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0RD1, bookL0, rowL0]
      rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
      ring_nf
  · left;norm_num [Layout.Loss,Patch.loss,clipL0RD1,bookL0,rowL0,signedX,signedY,signCoord]
  · norm_num [clipL0RD1,bookL0,signCoord]
  · norm_num [clipL0RD1,bookL0,signCoord]

def clipL0LU0 : Patch := ⟨(39/100),(-2/25),(100/89),(-100/89),0,(4/15),(121/2500),((Arc.root (9879/10000))/(25/11)),0,0⟩
theorem seamL0LU : ∃ t, Arc.Seam clipL0LU0 (10235641/4000000) (100170183/50000000) (34489/100000) (3449/10000) t ∧
    Tied bookL0.p (-10235641/4000000) (100170183/50000000) 3 0 := by
  have c : Arc.CutOK clipL0LU0 (10235641/4000000) (100170183/50000000) (34489/100000) (3449/10000) (812467/250000) := by
    have zr : Arc.root (9879/10000) ≤ (248483/250000) := Arc.root_le (by norm_num) (by norm_num)
    norm_num [Arc.CutOK,clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    linarith only [zr]
  obtain ⟨t,ht⟩ := Arc.seam clipL0LU0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL0,Fin.forall_fin_succ]⟩
#print axioms seamL0LU
theorem certifyL0LU0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (3449/10000)) : clipL0LU0.OK t := by
  have zr : Arc.root (9879/10000) ≤ (248483/250000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9879/10000) ^2=(9879/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL0LU0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL0LU0 (L:=(4/15))
    · norm_num [clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    norm_num [Test,clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL0LU0 (L:=(3443128183/11189560100))
    · norm_num [clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL0LU0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL0LU0

def clipL0LU1 : Patch := ⟨(-43/100),(167/100),(100/89),(-100/89),0,(4/15),(121/2500),((Arc.root (9879/10000))/(25/11)),0,0⟩
theorem certifyL0LU1 (t : ℝ) (l : (34489/100000) ≤ t) (h : t ≤ (11193/12500)) : clipL0LU1.OK t := by
  have zr : Arc.root (9879/10000) ≤ (248483/250000) := Arc.root_le (by norm_num) (by norm_num)
  have ze : Arc.root (9879/10000) ^2=(9879/10000) := Arc.root_sq (by norm_num)
  apply Arc.certified clipL0LU1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow,ze,Arc.root_pos]
  · apply Arc.endpoint clipL0LU1 (L:=(8607610138919/27973727802500))
    · norm_num [clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  · apply Arc.endpoint clipL0LU1 (L:=(309686700961/703833122500))
    · norm_num [clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
    · norm_num [max_le_iff,clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
      linarith only [zr]
    norm_num [Test,clipL0LU1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
#print axioms certifyL0LU1

def clipL0LU2 : Patch := ⟨(-43/100),(167/100),1,0,0,(11/25),0,0,0,0⟩
theorem certifyL0LU2 (t : ℝ) (l : (89543/100000) ≤ t) (h : t ≤ 1) : clipL0LU2.OK t := by
  apply Arc.certified clipL0LU2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LU2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL0LU2

theorem joinL0LU (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL0.At true false t := by
  obtain ⟨z,s,_⟩ := seamL0LU
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL0LU1 (a:=(89543/100000)) (b:=(11193/12500)) (by norm_num)
    (by norm_num [clipL0LU1,Patch.loss,X,Y]) (by norm_num [clipL0LU1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL0.join 3 (certifyL0LU0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := by linarith only [uz,s.1.2,hw.1]
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL0LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0LU0, bookL0, rowL0]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL0LU0,bookL0,rowL0,signedX,signedY,signCoord]
      ring
    · norm_num [clipL0LU0,bookL0,signCoord]
    · norm_num [clipL0LU0,bookL0,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL0.join 0 (certifyL0LU1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inl ⟨?_,?_⟩⟩
      · have ht : t ≤ w := uw
        have hx := x_dec lo ht
        norm_num [signedX,signCoord,Patch.loss,clipL0LU1] at sw ⊢
        linarith only [sw,hx]
      · norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0LU1, bookL0, rowL0]
        rw [← max_assoc,max_eq_left (le_trans (by norm_num) (le_max_left _ _))]
        ring_nf
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL0LU1,bookL0,rowL0,signedX,signedY,signCoord]
      ring
    · norm_num [clipL0LU1,bookL0,signCoord]
    · norm_num [clipL0LU1,bookL0,signCoord]
  refine bookL0.join 0 (certifyL0LU2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · unfold Layout.Allowed
    simp only [bookL0, rowL0, Bool.false_eq_true, ite_false]
    left
    norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0LU2, bookL0, rowL0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL0LU2,bookL0,rowL0,signedX,signedY,signCoord]
  · norm_num [clipL0LU2,bookL0,signCoord]
  · norm_num [clipL0LU2,bookL0,signCoord]

def clipL0LD0 : Patch := ⟨(39/100),(2/25),(100/89),(-100/89),0,(4/15),0,0,0,0⟩
theorem seamL0LD : ∃ t, Arc.Seam clipL0LD0 (134114557/50000000) (131032511/50000000) (20371/50000) (40743/100000) t ∧
    Tied bookL0.p (-134114557/50000000) (-131032511/50000000) 3 2 := by
  have c : Arc.CutOK clipL0LD0 (134114557/50000000) (131032511/50000000) (20371/50000) (40743/100000) (3749999/1000000) := by
    norm_num [Arc.CutOK,clipL0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y]
  obtain ⟨t,ht⟩ := Arc.seam clipL0LD0 c
  exact ⟨t,ht,by norm_num [Tied,edgeSq,pow2,bookL0,Fin.forall_fin_succ]⟩
#print axioms seamL0LD
theorem certifyL0LD0 (t : ℝ) (l : 0 ≤ t) (h : t ≤ (40743/100000)) : clipL0LD0.OK t := by
  apply Arc.certified clipL0LD0 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LD0,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL0LD0

def clipL0LD1 : Patch := ⟨(-69/100),(51/25),(100/89),(-100/89),0,(4/15),0,0,0,0⟩
theorem certifyL0LD1 (t : ℝ) (l : (20371/50000) ≤ t) (h : t ≤ (11193/12500)) : clipL0LD1.OK t := by
  apply Arc.certified clipL0LD1 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LD1,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL0LD1

def clipL0LD2 : Patch := ⟨(-69/100),(51/25),1,0,0,(4/15),0,0,0,0⟩
theorem certifyL0LD2 (t : ℝ) (l : (89543/100000) ≤ t) (h : t ≤ 1) : clipL0LD2.OK t := by
  apply Arc.certified clipL0LD2 _ _ _ l h
  · norm_num [Arc.Ready,Arc.Safe,clipL0LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,div_pow]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
  · norm_num [Arc.Endpoint,Patch.OK,Test,clipL0LD2,Patch.sq,Patch.loss,Patch.dot,Patch.lam,Patch.first,Patch.second,X,Y,max_def]
#print axioms certifyL0LD2

theorem joinL0LD (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) : bookL0.At true true t := by
  obtain ⟨z,s,_⟩ := seamL0LD
  obtain ⟨w,hw,sw⟩ := Arc.switch clipL0LD1 (a:=(89543/100000)) (b:=(11193/12500)) (by norm_num)
    (by norm_num [clipL0LD1,Patch.loss,X,Y]) (by norm_num [clipL0LD1,Patch.loss,X,Y])
  rcases le_total t z with uz|lz
  · refine bookL0.join 3 (certifyL0LD0 t lo (uz.trans s.1.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
      all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0LD0, bookL0, rowL0,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL0LD0,bookL0,rowL0,signedX,signedY,signCoord]
      ring
    · norm_num [clipL0LD0,bookL0,signCoord]
    · norm_num [clipL0LD0,bookL0,signCoord]
  rcases le_total t w with uw|lw
  · refine bookL0.join 2 (certifyL0LD1 t (s.1.1.trans lz) (uw.trans hw.2)) ?_ ?_ ?_ ?_
    · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
      refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
      all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0LD1, bookL0, rowL0,max_def]
    · refine Or.inr ⟨rfl,?_⟩
      norm_num [Layout.Loss,Patch.loss,clipL0LD1,bookL0,rowL0,signedX,signedY,signCoord]
      ring
    · norm_num [clipL0LD1,bookL0,signCoord]
    · norm_num [clipL0LD1,bookL0,signCoord]
  refine bookL0.join 2 (certifyL0LD2 t (hw.1.trans lw) hi) ?_ ?_ ?_ ?_
  · simp only [Layout.Allowed,bookL0, rowL0, Bool.false_eq_true, ite_false]
    refine Or.inr ⟨True.intro,Or.inr ⟨True.intro,True.intro,Or.inr ⟨True.intro,?_,?_⟩⟩⟩
    all_goals norm_num [Layout.Allowed, Layout.coeff, Layout.bK, Layout.b0, signedX, signedY, signCoord, Patch.lam, Patch.first, Patch.second, clipL0LD2, bookL0, rowL0,max_def]
  · left;norm_num [Layout.Loss,Patch.loss,clipL0LD2,bookL0,rowL0,signedX,signedY,signCoord]
  · norm_num [clipL0LD2,bookL0,signCoord]
  · norm_num [clipL0LD2,bookL0,signCoord]
theorem raysL0 : bookL0.DirectionsOK := by
  intro neg down t lo hi
  cases neg <;> cases down
  · exact joinL0RU t lo hi
  · exact joinL0RD t lo hi
  · exact joinL0LU t lo hi
  exact joinL0LD t lo hi
#print axioms raysL0
end
end Piercing.Simplified

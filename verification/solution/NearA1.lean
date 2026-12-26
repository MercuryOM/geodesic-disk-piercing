import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowA1 : Profile := ⟨0,(2/5),(229/250),(5/3),true,false,false⟩

def lineA1_13 : Line2 := ⟨(183/400),(-(33/500)),(33/500),(79/80)⟩
theorem nearA1_13 : rowA1.PairOK (289/200) (-(33/250)) (-(53/100)) 0 (191/500) (891/500) (193/500) (-(218/125)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(183/400))/(33/500)
  have lo : (-(460321/830872)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (406882/606639) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA1_13.xAt t := by unfold t;change X = (183/400) + (X-(183/400))/(33/500)*(33/500);rw [div_mul_cancel₀ _ (by norm_num : ((33/500):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA1_13.yAt t := by unfold t;norm_num [lineA1_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(13/100)) with upper|lo1
  · right;left
    exact ⟨lineA1_13.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=(2/5)) (e:=(-(229/250))) lo upper (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]), lineA1_13.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=(-(2/5))) (e:=(-(229/250))) lo upper (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])⟩
  rcases le_total t (1/10) with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineA1_13.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
  left
  exact ⟨lineA1_13.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=(2/5)) (e:=(229/250)) lo2 hi (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]), lineA1_13.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=0) (e:=(229/250)) lo2 hi (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])⟩
#print axioms nearA1_13

def lineA1_01 : Line2 := ⟨(1827/2000),(33/40),(957/1000),(1063/2000)⟩
theorem nearA1_01 : rowA1.PairOK (191/500) (891/500) (289/200) (-(33/250)) (193/500) (-(218/125)) (-(53/100)) 0 := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1827/2000))/(957/1000)
  have lo : (-(260996/606639)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA1_01.xAt t := by unfold t;change X = (1827/2000) + (X-(1827/2000))/(957/1000)*(957/1000);rw [div_mul_cancel₀ _ (by norm_num : ((957/1000):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA1_01.yAt t := by unfold t;norm_num [lineA1_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (127/50) with upper|lo1
  · left
    exact ⟨lineA1_01.segment (p:=(191/500)) (q:=(891/500)) (c:=1) (d:=(2/5)) (e:=(229/250)) lo upper (by norm_num [lineA1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]), lineA1_01.segment (p:=(191/500)) (q:=(891/500)) (c:=1) (d:=0) (e:=(229/250)) lo upper (by norm_num [lineA1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])⟩
  right;right;left
  exact lineA1_01.tail (p:=(191/500)) (q:=(891/500)) (c:=(-((191/500)^2+(891/500)^2+1)/2)) (d:=(191/500)) (e:=(891/500)) lo1 (by norm_num [lineA1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
#print axioms nearA1_01

def lineA1_12 : Line2 := ⟨(1831/2000),(-(469/500)),(403/500),(-(1059/2000))⟩
theorem nearA1_12 : rowA1.PairOK (289/200) (-(33/250)) (193/500) (-(218/125)) (191/500) (891/500) (-(53/100)) 0 := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1831/2000))/(403/500)
  have lo : (-(509827/830872)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA1_12.xAt t := by unfold t;change X = (1831/2000) + (X-(1831/2000))/(403/500)*(403/500);rw [div_mul_cancel₀ _ (by norm_num : ((403/500):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA1_12.yAt t := by unfold t;norm_num [lineA1_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (149/100) with upper|lo1
  · right;left
    exact ⟨lineA1_12.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=(2/5)) (e:=(-(229/250))) lo upper (by norm_num [lineA1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]), lineA1_12.segment (p:=(289/200)) (q:=(-(33/250))) (c:=1) (d:=(-(2/5))) (e:=(-(229/250))) lo upper (by norm_num [lineA1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])⟩
  right;right;left
  exact lineA1_12.tail (p:=(289/200)) (q:=(-(33/250))) (c:=(-((289/200)^2+(-(33/250))^2+1)/2)) (d:=(289/200)) (e:=(-(33/250))) lo1 (by norm_num [lineA1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
#print axioms nearA1_12

def lineA1_23 : Line2 := ⟨(-(9/125)),(-(109/125)),(-(109/125)),(-(229/500))⟩
theorem nearA1_23 : rowA1.PairOK (193/500) (-(218/125)) (-(53/100)) 0 (191/500) (891/500) (289/200) (-(33/250)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(9/125)))/(-(109/125))
  have lo : (-(1878741/3323488)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA1_23.xAt t := by unfold t;change X = (-(9/125)) + (X-(-(9/125)))/(-(109/125))*(-(109/125));rw [div_mul_cancel₀ _ (by norm_num : ((-(109/125)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA1_23.yAt t := by unfold t;norm_num [lineA1_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (163/100) with upper|lo1
  · right;left
    exact ⟨lineA1_23.segment (p:=(193/500)) (q:=(-(218/125))) (c:=1) (d:=(2/5)) (e:=(-(229/250))) lo upper (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]), lineA1_23.segment (p:=(193/500)) (q:=(-(218/125))) (c:=1) (d:=(-(2/5))) (e:=(-(229/250))) lo upper (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])⟩
  right;right;right;left
  have w := lineA1_23.tail (p:=(193/500)) (q:=(-(218/125))) (c:=(-((193/500)^2+(-(218/125))^2)/(2*rowA1.A))) (d:=((193/500)/rowA1.A-1)) (e:=((-(218/125))/rowA1.A)) lo1 (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
  have z := lineA1_23.tail (p:=(193/500)) (q:=(-(218/125))) (c:=(-((193/500)^2+(-(218/125))^2)/(2*rowA1.A))) (d:=((193/500)/rowA1.A-1)) (e:=((-(218/125))/rowA1.A-0)) lo1 (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
  exact ⟨w,z,z,w⟩
#print axioms nearA1_23

def lineA1_30 : Line2 := ⟨(-(37/500)),(891/1000),(-(891/1000)),(57/125)⟩
theorem nearA1_30 : rowA1.PairOK (-(53/100)) 0 (191/500) (891/500) (289/200) (-(33/250)) (193/500) (-(218/125)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(37/500)))/(-(891/1000))
  have lo : (-(2352073/3639834)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA1_30.xAt t := by unfold t;change X = (-(37/500)) + (X-(-(37/500)))/(-(891/1000))*(-(891/1000));rw [div_mul_cancel₀ _ (by norm_num : ((-(891/1000)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA1_30.yAt t := by unfold t;norm_num [lineA1_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (159/100) with upper|lo1
  · left
    exact ⟨lineA1_30.segment (p:=(-(53/100))) (q:=0) (c:=1) (d:=(2/5)) (e:=(229/250)) lo upper (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]), lineA1_30.segment (p:=(-(53/100))) (q:=0) (c:=1) (d:=0) (e:=(229/250)) lo upper (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])⟩
  right;right;right;left
  have w := lineA1_30.tail (p:=(-(53/100))) (q:=0) (c:=(-((-(53/100))^2+0^2)/(2*rowA1.A))) (d:=((-(53/100))/rowA1.A-1)) (e:=(0/rowA1.A)) lo1 (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
  have z := lineA1_30.tail (p:=(-(53/100))) (q:=0) (c:=(-((-(53/100))^2+0^2)/(2*rowA1.A))) (d:=((-(53/100))/rowA1.A-1)) (e:=(0/rowA1.A-0)) lo1 (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1]) (by norm_num [lineA1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA1])
  exact ⟨w,z,z,w⟩
#print axioms nearA1_30

def lineA1_02 : Line2 := ⟨(48/125),(19/1000),(1763/1000),(1/500)⟩
theorem nearA1_02 : rowA1.PairOK (191/500) (891/500) (193/500) (-(218/125)) (289/200) (-(33/250)) (-(53/100)) 0 := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(48/125))/(1763/1000)
  have lo : (94684/134285) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(1959651/3740482)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearA1_02
end
end Piercing.Simplified

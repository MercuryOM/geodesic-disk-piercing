import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL4 : Profile := ⟨(31/100),(9/25),(233/250),(25/16),true,true,false⟩

def lineL4_13 : Line2 := ⟨(1139/2000),(-(3/1000)),(41/1000),(1943/2000)⟩
theorem nearL4_13 : rowL4.PairOK (1541/1000) (-(11/250)) (-(201/500)) (19/500) (71/200) (917/500) (193/500) (-(181/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1139/2000))/(41/1000)
  have lo : (-(588357/881512)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (1237543/1775851) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL4_13.xAt t := by unfold t;change X = (1139/2000) + (X-(1139/2000))/(41/1000)*(41/1000);rw [div_mul_cancel₀ _ (by norm_num : ((41/1000):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL4_13.yAt t := by unfold t;norm_num [lineL4_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(11/50)) with upper|lo1
  · right;left
    exact ⟨lineL4_13.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=(9/25)) (e:=(-(233/250))) lo upper (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]), lineL4_13.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=(-(9/25))) (e:=(-(233/250))) lo upper (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL4_13.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  left
  exact ⟨lineL4_13.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=(9/25)) (e:=(233/250)) lo2 hi (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]), lineL4_13.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=0) (e:=(233/250)) lo2 hi (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])⟩
#print axioms nearL4_13

def lineL4_01 : Line2 := ⟨(237/250),(179/200),(939/1000),(593/1000)⟩
theorem nearL4_01 : rowL4.PairOK (71/200) (917/500) (1541/1000) (-(11/250)) (193/500) (-(181/100)) (-(201/500)) (19/500) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(237/250))/(939/1000)
  have lo : (-(1323579/3551702)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL4_01.xAt t := by unfold t;change X = (237/250) + (X-(237/250))/(939/1000)*(939/1000);rw [div_mul_cancel₀ _ (by norm_num : ((939/1000):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL4_01.yAt t := by unfold t;norm_num [lineL4_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (12/5) with upper|lo1
  · left
    exact ⟨lineL4_01.segment (p:=(71/200)) (q:=(917/500)) (c:=1) (d:=(9/25)) (e:=(233/250)) lo upper (by norm_num [lineL4_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]), lineL4_01.segment (p:=(71/200)) (q:=(917/500)) (c:=1) (d:=0) (e:=(233/250)) lo upper (by norm_num [lineL4_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])⟩
  right;right;left
  exact lineL4_01.tail (p:=(71/200)) (q:=(917/500)) (c:=(-((71/200)^2+(917/500)^2+1)/2)) (d:=(71/200)) (e:=(917/500)) lo1 (by norm_num [lineL4_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
#print axioms nearL4_01

def lineL4_12 : Line2 := ⟨(1927/2000),(-(927/1000)),(883/1000),(-(231/400))⟩
theorem nearL4_12 : rowL4.PairOK (1541/1000) (-(11/250)) (193/500) (-(181/100)) (71/200) (917/500) (-(201/500)) (19/500) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1927/2000))/(883/1000)
  have lo : (-(420655/881512)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL4_12.xAt t := by unfold t;change X = (1927/2000) + (X-(1927/2000))/(883/1000)*(883/1000);rw [div_mul_cancel₀ _ (by norm_num : ((883/1000):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL4_12.yAt t := by unfold t;norm_num [lineL4_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (7/5) with upper|lo1
  · right;left
    exact ⟨lineL4_12.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=(9/25)) (e:=(-(233/250))) lo upper (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]), lineL4_12.segment (p:=(1541/1000)) (q:=(-(11/250))) (c:=1) (d:=(-(9/25))) (e:=(-(233/250))) lo upper (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])⟩
  rcases le_total t (37/25) with upper|lo2
  · refine Profile.at_rate rowL4 (s:=lineL4_12) (t:=t) rfl ?_ ?_
    · exact Or.inr (by simpa using lineL4_12.band (c:=0) (d:=1) (e:=0) lo1 upper (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]))
    refine lineL4_12.rate_segment lo1 upper (by norm_num [rowL4]) (by norm_num [rowL4]) ?_ ?_
    · exact lineL4_12.of_cert (z:=(2801899416467336359/1000000000000000000)) (by norm_num [rowL4]) (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
    · exact lineL4_12.of_cert (z:=(1442991563176999313/500000000000000000)) (by norm_num [rowL4]) (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  right;right;left
  exact lineL4_12.tail (p:=(1541/1000)) (q:=(-(11/250))) (c:=(-((1541/1000)^2+(-(11/250))^2+1)/2)) (d:=(1541/1000)) (e:=(-(11/250))) lo2 (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
#print axioms nearL4_12

def lineL4_23 : Line2 := ⟨(-(1/125)),(-(443/500)),(-(231/250)),(-(197/500))⟩
theorem nearL4_23 : rowL4.PairOK (193/500) (-(181/100)) (-(201/500)) (19/500) (71/200) (917/500) (1541/1000) (-(11/250)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(1/125)))/(-(231/250))
  have lo : (-(2099353/3526048)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL4_23.xAt t := by unfold t;change X = (-(1/125)) + (X-(-(1/125)))/(-(231/250))*(-(231/250));rw [div_mul_cancel₀ _ (by norm_num : ((-(231/250)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL4_23.yAt t := by unfold t;norm_num [lineL4_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (3/2) with upper|lo1
  · right;left
    exact ⟨lineL4_23.segment (p:=(193/500)) (q:=(-(181/100))) (c:=1) (d:=(9/25)) (e:=(-(233/250))) lo upper (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]), lineL4_23.segment (p:=(193/500)) (q:=(-(181/100))) (c:=1) (d:=(-(9/25))) (e:=(-(233/250))) lo upper (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])⟩
  rcases le_total t (21/10) with upper|lo2
  · right;right;right;right;right;left
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · simpa using lineL4_23.band (c:=0) (d:=-1) (e:=0) lo1 upper (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
    · simpa using lineL4_23.band (c:=0) (d:=0) (e:=-1) lo1 upper (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
    · exact lineL4_23.segment (p:=(193/500)) (q:=(-(181/100))) (c:=1) (d:=0) (e:=(-(233/250))) lo1 upper (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
    · exact lineL4_23.segment (p:=(193/500)) (q:=(-(181/100))) (c:=1) (d:=0.13) (e:=(-0.991)) lo1 upper (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  right;right;right;left
  have w := lineL4_23.tail (p:=(193/500)) (q:=(-(181/100))) (c:=(-((193/500)^2+(-(181/100))^2)/(2*rowL4.A))) (d:=((193/500)/rowL4.A-1)) (e:=((-(181/100))/rowL4.A)) lo2 (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  have z := lineL4_23.tail (p:=(193/500)) (q:=(-(181/100))) (c:=(-((193/500)^2+(-(181/100))^2)/(2*rowL4.A))) (d:=((193/500)/rowL4.A-1)) (e:=((-(181/100))/rowL4.A-0)) lo2 (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  exact ⟨w,z,z,w⟩
#print axioms nearL4_23

def lineL4_30 : Line2 := ⟨(-(47/2000)),(117/125),(-(449/500)),(757/2000)⟩
theorem nearL4_30 : rowL4.PairOK (-(201/500)) (19/500) (71/200) (917/500) (1541/1000) (-(11/250)) (193/500) (-(181/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(47/2000)))/(-(449/500))
  have lo : (-(1229197/1775851)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL4_30.xAt t := by unfold t;change X = (-(47/2000)) + (X-(-(47/2000)))/(-(449/500))*(-(449/500));rw [div_mul_cancel₀ _ (by norm_num : ((-(449/500)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL4_30.yAt t := by unfold t;norm_num [lineL4_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (167/100) with upper|lo1
  · left
    exact ⟨lineL4_30.segment (p:=(-(201/500))) (q:=(19/500)) (c:=1) (d:=(9/25)) (e:=(233/250)) lo upper (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]), lineL4_30.segment (p:=(-(201/500))) (q:=(19/500)) (c:=1) (d:=0) (e:=(233/250)) lo upper (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])⟩
  right;right;right;left
  have w := lineL4_30.tail (p:=(-(201/500))) (q:=(19/500)) (c:=(-((-(201/500))^2+(19/500)^2)/(2*rowL4.A))) (d:=((-(201/500))/rowL4.A-1)) (e:=((19/500)/rowL4.A)) lo1 (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  have z := lineL4_30.tail (p:=(-(201/500))) (q:=(19/500)) (c:=(-((-(201/500))^2+(19/500)^2)/(2*rowL4.A))) (d:=((-(201/500))/rowL4.A-1)) (e:=((19/500)/rowL4.A-0)) lo1 (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4]) (by norm_num [lineL4_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL4])
  exact ⟨w,z,z,w⟩
#print axioms nearL4_30

def lineL4_02 : Line2 := ⟨(741/2000),(3/250),(911/500),(31/2000)⟩
theorem nearL4_02 : rowL4.PairOK (71/200) (917/500) (193/500) (-(181/100)) (1541/1000) (-(11/250)) (-(201/500)) (19/500) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(741/2000))/(911/500)
  have lo : (680623/703546) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(973359/2131783)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL4_02
end
end Piercing.Simplified

import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL5 : Profile := ⟨(9/25),(21/50),(907/1000),(50/29),true,true,false⟩

def lineL5_13 : Line2 := ⟨(99/200),(1/100),(2/25),(191/200)⟩
theorem nearL5_13 : rowL5.PairOK (29/20) (-(7/100)) (-(23/50)) (9/100) (39/100) (187/100) (7/20) (-(49/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(99/200))/(2/25)
  have lo : (-(1755/2227)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (12761/17679) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL5_13.xAt t := by unfold t;change X = (99/200) + (X-(99/200))/(2/25)*(2/25);rw [div_mul_cancel₀ _ (by norm_num : ((2/25):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL5_13.yAt t := by unfold t;norm_num [lineL5_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(23/100)) with upper|lo1
  · right;left
    exact ⟨lineL5_13.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=(21/50)) (e:=(-(907/1000))) lo upper (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]), lineL5_13.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=(-(21/50))) (e:=(-(907/1000))) lo upper (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL5_13.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  left
  exact ⟨lineL5_13.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=(21/50)) (e:=(907/1000)) lo2 hi (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]), lineL5_13.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=0) (e:=(907/1000)) lo2 hi (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])⟩
#print axioms nearL5_13

def lineL5_01 : Line2 := ⟨(23/25),(9/10),(97/100),(53/100)⟩
theorem nearL5_01 : rowL5.PairOK (39/100) (187/100) (29/20) (-(7/100)) (7/20) (-(49/25)) (-(23/50)) (9/100) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(23/25))/(97/100)
  have lo : (-(13387/35358)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL5_01.xAt t := by unfold t;change X = (23/25) + (X-(23/25))/(97/100)*(97/100);rw [div_mul_cancel₀ _ (by norm_num : ((97/100):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL5_01.yAt t := by unfold t;norm_num [lineL5_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (23/10) with upper|lo1
  · left
    exact ⟨lineL5_01.segment (p:=(39/100)) (q:=(187/100)) (c:=1) (d:=(21/50)) (e:=(907/1000)) lo upper (by norm_num [lineL5_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]), lineL5_01.segment (p:=(39/100)) (q:=(187/100)) (c:=1) (d:=0) (e:=(907/1000)) lo upper (by norm_num [lineL5_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])⟩
  right;right;left
  exact lineL5_01.tail (p:=(39/100)) (q:=(187/100)) (c:=(-((39/100)^2+(187/100)^2+1)/2)) (d:=(39/100)) (e:=(187/100)) lo1 (by norm_num [lineL5_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
#print axioms nearL5_01

def lineL5_12 : Line2 := ⟨(9/10),(-(203/200)),(189/200),(-(11/20))⟩
theorem nearL5_12 : rowL5.PairOK (29/20) (-(7/100)) (7/20) (-(49/25)) (39/100) (187/100) (-(23/50)) (9/100) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(9/10))/(189/200)
  have lo : (-(1103/2227)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL5_12.xAt t := by unfold t;change X = (9/10) + (X-(9/10))/(189/200)*(189/200);rw [div_mul_cancel₀ _ (by norm_num : ((189/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL5_12.yAt t := by unfold t;norm_num [lineL5_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (11/10) with upper|lo1
  · right;left
    exact ⟨lineL5_12.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=(21/50)) (e:=(-(907/1000))) lo upper (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]), lineL5_12.segment (p:=(29/20)) (q:=(-(7/100))) (c:=1) (d:=(-(21/50))) (e:=(-(907/1000))) lo upper (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])⟩
  rcases le_total t (8/5) with upper|lo2
  · refine Profile.at_rate rowL5 (s:=lineL5_12) (t:=t) rfl ?_ ?_
    · exact Or.inr (by simpa using lineL5_12.band (c:=0) (d:=1) (e:=0) lo1 upper (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]))
    refine lineL5_12.rate_segment lo1 upper (by norm_num [rowL5]) (by norm_num [rowL5]) ?_ ?_
    · exact lineL5_12.of_cert (z:=(631766385323720749/250000000000000000)) (by norm_num [rowL5]) (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
    · exact lineL5_12.of_cert (z:=(3067371676207498659/1000000000000000000)) (by norm_num [rowL5]) (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  right;right;left
  exact lineL5_12.tail (p:=(29/20)) (q:=(-(7/100))) (c:=(-((29/20)^2+(-(7/100))^2+1)/2)) (d:=(29/20)) (e:=(-(7/100))) lo2 (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
#print axioms nearL5_12

def lineL5_23 : Line2 := ⟨(-(11/200)),(-(187/200)),(-(41/40)),(-(81/200))⟩
theorem nearL5_23 : rowL5.PairOK (7/20) (-(49/25)) (-(23/50)) (9/100) (39/100) (187/100) (29/20) (-(7/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(11/200)))/(-(41/40))
  have lo : (-(1058/2227)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL5_23.xAt t := by unfold t;change X = (-(11/200)) + (X-(-(11/200)))/(-(41/40))*(-(41/40));rw [div_mul_cancel₀ _ (by norm_num : ((-(41/40)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL5_23.yAt t := by unfold t;norm_num [lineL5_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (6/5) with upper|lo1
  · right;left
    exact ⟨lineL5_23.segment (p:=(7/20)) (q:=(-(49/25))) (c:=1) (d:=(21/50)) (e:=(-(907/1000))) lo upper (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]), lineL5_23.segment (p:=(7/20)) (q:=(-(49/25))) (c:=1) (d:=(-(21/50))) (e:=(-(907/1000))) lo upper (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])⟩
  rcases le_total t (19/10) with upper|lo2
  · right;right;right;right;right;left
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · simpa using lineL5_23.band (c:=0) (d:=-1) (e:=0) lo1 upper (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
    · simpa using lineL5_23.band (c:=0) (d:=0) (e:=-1) lo1 upper (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
    · exact lineL5_23.segment (p:=(7/20)) (q:=(-(49/25))) (c:=1) (d:=0) (e:=(-(907/1000))) lo1 upper (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
    · exact lineL5_23.segment (p:=(7/20)) (q:=(-(49/25))) (c:=1) (d:=0.13) (e:=(-0.991)) lo1 upper (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  right;right;right;left
  have w := lineL5_23.tail (p:=(7/20)) (q:=(-(49/25))) (c:=(-((7/20)^2+(-(49/25))^2)/(2*rowL5.A))) (d:=((7/20)/rowL5.A-1)) (e:=((-(49/25))/rowL5.A)) lo2 (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  have z := lineL5_23.tail (p:=(7/20)) (q:=(-(49/25))) (c:=(-((7/20)^2+(-(49/25))^2)/(2*rowL5.A))) (d:=((7/20)/rowL5.A-1)) (e:=((-(49/25))/rowL5.A-0)) lo2 (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  exact ⟨w,z,z,w⟩
#print axioms nearL5_23

def lineL5_30 : Line2 := ⟨(-(7/200)),(49/50),(-(89/100)),(17/40)⟩
theorem nearL5_30 : rowL5.PairOK (-(23/50)) (9/100) (39/100) (187/100) (29/20) (-(7/100)) (7/20) (-(49/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(7/200)))/(-(89/100))
  have lo : (-(11675/17679)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL5_30.xAt t := by unfold t;change X = (-(7/200)) + (X-(-(7/200)))/(-(89/100))*(-(89/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(89/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL5_30.yAt t := by unfold t;norm_num [lineL5_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (8/5) with upper|lo1
  · left
    exact ⟨lineL5_30.segment (p:=(-(23/50))) (q:=(9/100)) (c:=1) (d:=(21/50)) (e:=(907/1000)) lo upper (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]), lineL5_30.segment (p:=(-(23/50))) (q:=(9/100)) (c:=1) (d:=0) (e:=(907/1000)) lo upper (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])⟩
  right;right;right;left
  have w := lineL5_30.tail (p:=(-(23/50))) (q:=(9/100)) (c:=(-((-(23/50))^2+(9/100)^2)/(2*rowL5.A))) (d:=((-(23/50))/rowL5.A-1)) (e:=((9/100)/rowL5.A)) lo1 (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  have z := lineL5_30.tail (p:=(-(23/50))) (q:=(9/100)) (c:=(-((-(23/50))^2+(9/100)^2)/(2*rowL5.A))) (d:=((-(23/50))/rowL5.A-1)) (e:=((9/100)/rowL5.A-0)) lo1 (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5]) (by norm_num [lineL5_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL5])
  exact ⟨w,z,z,w⟩
#print axioms nearL5_30

def lineL5_02 : Line2 := ⟨(37/100),(-(9/200)),(383/200),(-(1/50))⟩
theorem nearL5_02 : rowL5.PairOK (39/100) (187/100) (7/20) (-(49/25)) (29/20) (-(7/100)) (-(23/50)) (9/100) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(37/100))/(383/200)
  have lo : (29605/31843) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(12503/20687)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL5_02
end
end Piercing.Simplified

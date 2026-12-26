import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowA3 : Profile := ⟨(1/2),(3/5),(4/5),(5/2),true,false,false⟩

def lineA3_13 : Line2 := ⟨(13/25),(-(1/50)),(-(3/100)),(23/25)⟩
theorem nearA3_13 : rowA3.PairOK (36/25) (1/100) (-(2/5)) (-(1/20)) (9/50) (209/100) (19/100) (-(12/5)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(13/25))/(-(3/100))
  have lo : (-(24630/21797)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (9301/9757) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA3_13.xAt t := by unfold t;change X = (13/25) + (X-(13/25))/(-(3/100))*(-(3/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(3/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA3_13.yAt t := by unfold t;norm_num [lineA3_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(41/100)) with upper|lo1
  · right;left
    exact ⟨lineA3_13.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=(3/5)) (e:=(-(4/5))) lo upper (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]), lineA3_13.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=(-(3/5))) (e:=(-(4/5))) lo upper (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineA3_13.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  left
  exact ⟨lineA3_13.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=(3/5)) (e:=(4/5)) lo2 hi (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]), lineA3_13.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=0) (e:=(4/5)) lo2 hi (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])⟩
#print axioms nearA3_13

def lineA3_01 : Line2 := ⟨(81/100),(21/20),(26/25),(63/100)⟩
theorem nearA3_01 : rowA3.PairOK (9/50) (209/100) (36/25) (1/100) (19/100) (-(12/5)) (-(2/5)) (-(1/20)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(81/100))/(26/25)
  have lo : (-(2989/9757)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA3_01.xAt t := by unfold t;change X = (81/100) + (X-(81/100))/(26/25)*(26/25);rw [div_mul_cancel₀ _ (by norm_num : ((26/25):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA3_01.yAt t := by unfold t;norm_num [lineA3_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (11/5) with upper|lo1
  · left
    exact ⟨lineA3_01.segment (p:=(9/50)) (q:=(209/100)) (c:=1) (d:=(3/5)) (e:=(4/5)) lo upper (by norm_num [lineA3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]), lineA3_01.segment (p:=(9/50)) (q:=(209/100)) (c:=1) (d:=0) (e:=(4/5)) lo upper (by norm_num [lineA3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])⟩
  right;right;left
  exact lineA3_01.tail (p:=(9/50)) (q:=(209/100)) (c:=(-((9/50)^2+(209/100)^2+1)/2)) (d:=(9/50)) (e:=(209/100)) lo1 (by norm_num [lineA3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
#print axioms nearA3_01

def lineA3_12 : Line2 := ⟨(163/200),(-(239/200)),(241/200),(-(5/8))⟩
theorem nearA3_12 : rowA3.PairOK (36/25) (1/100) (19/100) (-(12/5)) (9/50) (209/100) (-(2/5)) (-(1/20)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(163/200))/(241/200)
  have lo : (-(4723/21797)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA3_12.xAt t := by unfold t;change X = (163/200) + (X-(163/200))/(241/200)*(241/200);rw [div_mul_cancel₀ _ (by norm_num : ((241/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA3_12.yAt t := by unfold t;norm_num [lineA3_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (1/5) with upper|lo1
  · right;left
    exact ⟨lineA3_12.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=(3/5)) (e:=(-(4/5))) lo upper (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]), lineA3_12.segment (p:=(36/25)) (q:=(1/100)) (c:=1) (d:=(-(3/5))) (e:=(-(4/5))) lo upper (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])⟩
  rcases le_total t (191/100) with upper|lo2
  · refine Profile.at_rate rowA3 (s:=lineA3_12) (t:=t) rfl ?_ ?_
    · exact Or.inl rfl
    refine lineA3_12.rate_segment lo1 upper (by norm_num [rowA3]) (by norm_num [rowA3]) ?_ ?_
    · exact lineA3_12.of_cert (z:=(1690424798682272053/1000000000000000000)) (by norm_num [rowA3]) (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
    · exact lineA3_12.of_cert (z:=(981676196137249729/250000000000000000)) (by norm_num [rowA3]) (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  right;right;left
  exact lineA3_12.tail (p:=(36/25)) (q:=(1/100)) (c:=(-((36/25)^2+(1/100)^2+1)/2)) (d:=(36/25)) (e:=(1/100)) lo2 (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
#print axioms nearA3_12

def lineA3_23 : Line2 := ⟨(-(21/200)),(-(49/40)),(-(47/40)),(-(59/200))⟩
theorem nearA3_23 : rowA3.PairOK (19/100) (-(12/5)) (-(2/5)) (-(1/20)) (9/50) (209/100) (36/25) (1/100) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(21/200)))/(-(47/40))
  have lo : (-(12223/21797)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA3_23.xAt t := by unfold t;change X = (-(21/200)) + (X-(-(21/200)))/(-(47/40))*(-(47/40));rw [div_mul_cancel₀ _ (by norm_num : ((-(47/40)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA3_23.yAt t := by unfold t;norm_num [lineA3_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (7/10) with upper|lo1
  · right;left
    exact ⟨lineA3_23.segment (p:=(19/100)) (q:=(-(12/5))) (c:=1) (d:=(3/5)) (e:=(-(4/5))) lo upper (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]), lineA3_23.segment (p:=(19/100)) (q:=(-(12/5))) (c:=1) (d:=(-(3/5))) (e:=(-(4/5))) lo upper (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])⟩
  rcases le_total t (8/5) with upper|lo2
  · refine Profile.at_rate rowA3 (s:=lineA3_23) (t:=t) rfl ?_ ?_
    · exact Or.inl rfl
    refine lineA3_23.rate_segment lo1 upper (by norm_num [rowA3]) (by norm_num [rowA3]) ?_ ?_
    · exact lineA3_23.of_cert (z:=(1705710555750887061/1000000000000000000)) (by norm_num [rowA3]) (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
    · exact lineA3_23.of_cert (z:=(2611519481068444949/1000000000000000000)) (by norm_num [rowA3]) (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  right;right;right;left
  have w := lineA3_23.tail (p:=(19/100)) (q:=(-(12/5))) (c:=(-((19/100)^2+(-(12/5))^2)/(2*rowA3.A))) (d:=((19/100)/rowA3.A-1)) (e:=((-(12/5))/rowA3.A)) lo2 (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  have z := lineA3_23.tail (p:=(19/100)) (q:=(-(12/5))) (c:=(-((19/100)^2+(-(12/5))^2)/(2*rowA3.A))) (d:=((19/100)/rowA3.A-1)) (e:=((-(12/5))/rowA3.A-0)) lo2 (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  exact ⟨w,z,z,w⟩
#print axioms nearA3_23

def lineA3_30 : Line2 := ⟨(-(11/100)),(51/50),(-(107/100)),(29/100)⟩
theorem nearA3_30 : rowA3.PairOK (-(2/5)) (-(1/20)) (9/50) (209/100) (36/25) (1/100) (19/100) (-(12/5)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(11/100)))/(-(107/100))
  have lo : (-(5484/9757)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA3_30.xAt t := by unfold t;change X = (-(11/100)) + (X-(-(11/100)))/(-(107/100))*(-(107/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(107/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA3_30.yAt t := by unfold t;norm_num [lineA3_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (4/5) with upper|lo1
  · left
    exact ⟨lineA3_30.segment (p:=(-(2/5))) (q:=(-(1/20))) (c:=1) (d:=(3/5)) (e:=(4/5)) lo upper (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]), lineA3_30.segment (p:=(-(2/5))) (q:=(-(1/20))) (c:=1) (d:=0) (e:=(4/5)) lo upper (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])⟩
  rcases le_total t (7/4) with upper|lo2
  · refine Profile.at_rate rowA3 (s:=lineA3_30) (t:=t) rfl ?_ ?_
    · exact Or.inl rfl
    refine lineA3_30.rate_segment lo1 upper (by norm_num [rowA3]) (by norm_num [rowA3]) ?_ ?_
    · exact lineA3_30.of_cert (z:=(63253901065467891/40000000000000000)) (by norm_num [rowA3]) (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
    · exact lineA3_30.of_cert (z:=(500542206012639857/200000000000000000)) (by norm_num [rowA3]) (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  right;right;right;left
  have w := lineA3_30.tail (p:=(-(2/5))) (q:=(-(1/20))) (c:=(-((-(2/5))^2+(-(1/20))^2)/(2*rowA3.A))) (d:=((-(2/5))/rowA3.A-1)) (e:=((-(1/20))/rowA3.A)) lo2 (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  have z := lineA3_30.tail (p:=(-(2/5))) (q:=(-(1/20))) (c:=(-((-(2/5))^2+(-(1/20))^2)/(2*rowA3.A))) (d:=((-(2/5))/rowA3.A-1)) (e:=((-(1/20))/rowA3.A-0)) lo2 (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3]) (by norm_num [lineA3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA3])
  exact ⟨w,z,z,w⟩
#print axioms nearA3_30

def lineA3_02 : Line2 := ⟨(37/200),(-(31/200)),(449/200),(1/200)⟩
theorem nearA3_02 : rowA3.PairOK (9/50) (209/100) (19/100) (-(12/5)) (36/25) (1/100) (-(2/5)) (-(1/20)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(37/200))/(449/200)
  have lo : (11717/6564) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(17189/28183)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearA3_02
end
end Piercing.Simplified

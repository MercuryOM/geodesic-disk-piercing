import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowA2 : Profile := ⟨(2/5),(1/2),(433/500),2,true,false,false⟩

def lineA2_13 : Line2 := ⟨(53/125),(-(23/1000)),(31/1000),(487/500)⟩
theorem nearA2_13 : rowA2.PairOK (699/500) (-(27/500)) (-(11/20)) (1/125) (83/250) (953/500) (67/200) (-(869/500)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(53/125))/(31/1000)
  have lo : (-(666503/1115446)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (694967/937997) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA2_13.xAt t := by unfold t;change X = (53/125) + (X-(53/125))/(31/1000)*(31/1000);rw [div_mul_cancel₀ _ (by norm_num : ((31/1000):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA2_13.yAt t := by unfold t;norm_num [lineA2_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(23/100)) with upper|lo1
  · right;left
    exact ⟨lineA2_13.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=(1/2)) (e:=(-(433/500))) lo upper (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]), lineA2_13.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=(-(1/2))) (e:=(-(433/500))) lo upper (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineA2_13.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  left
  exact ⟨lineA2_13.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=(1/2)) (e:=(433/500)) lo2 hi (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]), lineA2_13.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=0) (e:=(433/500)) lo2 hi (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])⟩
#print axioms nearA2_13

def lineA2_01 : Line2 := ⟨(173/200),(463/500),(49/50),(533/1000)⟩
theorem nearA2_01 : rowA2.PairOK (83/250) (953/500) (699/500) (-(27/500)) (67/200) (-(869/500)) (-(11/20)) (1/125) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(173/200))/(49/50)
  have lo : (-(400115/937997)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA2_01.xAt t := by unfold t;change X = (173/200) + (X-(173/200))/(49/50)*(49/50);rw [div_mul_cancel₀ _ (by norm_num : ((49/50):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA2_01.yAt t := by unfold t;norm_num [lineA2_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (241/100) with upper|lo1
  · left
    exact ⟨lineA2_01.segment (p:=(83/250)) (q:=(953/500)) (c:=1) (d:=(1/2)) (e:=(433/500)) lo upper (by norm_num [lineA2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]), lineA2_01.segment (p:=(83/250)) (q:=(953/500)) (c:=1) (d:=0) (e:=(433/500)) lo upper (by norm_num [lineA2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])⟩
  right;right;left
  exact lineA2_01.tail (p:=(83/250)) (q:=(953/500)) (c:=(-((83/250)^2+(953/500)^2+1)/2)) (d:=(83/250)) (e:=(953/500)) lo1 (by norm_num [lineA2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
#print axioms nearA2_01

def lineA2_12 : Line2 := ⟨(1733/2000),(-(112/125)),(421/500),(-(1063/2000))⟩
theorem nearA2_12 : rowA2.PairOK (699/500) (-(27/500)) (67/200) (-(869/500)) (83/250) (953/500) (-(11/20)) (1/125) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1733/2000))/(421/500)
  have lo : (-(305372/557723)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA2_12.xAt t := by unfold t;change X = (1733/2000) + (X-(1733/2000))/(421/500)*(421/500);rw [div_mul_cancel₀ _ (by norm_num : ((421/500):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA2_12.yAt t := by unfold t;norm_num [lineA2_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (9/10) with upper|lo1
  · right;left
    exact ⟨lineA2_12.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=(1/2)) (e:=(-(433/500))) lo upper (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]), lineA2_12.segment (p:=(699/500)) (q:=(-(27/500))) (c:=1) (d:=(-(1/2))) (e:=(-(433/500))) lo upper (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])⟩
  rcases le_total t (211/100) with upper|lo2
  · refine Profile.at_rate rowA2 (s:=lineA2_12) (t:=t) rfl ?_ ?_
    · exact Or.inl rfl
    refine lineA2_12.rate_segment lo1 upper (by norm_num [rowA2]) (by norm_num [rowA2]) ?_ ?_
    · exact lineA2_12.of_cert (z:=(2127719063339894973/1000000000000000000)) (by norm_num [rowA2]) (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
    · exact lineA2_12.of_cert (z:=(207818358569909329/62500000000000000)) (by norm_num [rowA2]) (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  right;right;left
  exact lineA2_12.tail (p:=(699/500)) (q:=(-(27/500))) (c:=(-((699/500)^2+(-(27/500))^2+1)/2)) (d:=(699/500)) (e:=(-(27/500))) lo2 (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
#print axioms nearA2_12

def lineA2_23 : Line2 := ⟨(-(43/400)),(-(173/200)),(-(873/1000)),(-(177/400))⟩
theorem nearA2_23 : rowA2.PairOK (67/200) (-(869/500)) (-(11/20)) (1/125) (83/250) (953/500) (699/500) (-(27/500)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(43/400)))/(-(873/1000))
  have lo : (-(983158/1673169)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA2_23.xAt t := by unfold t;change X = (-(43/400)) + (X-(-(43/400)))/(-(873/1000))*(-(873/1000));rw [div_mul_cancel₀ _ (by norm_num : ((-(873/1000)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA2_23.yAt t := by unfold t;norm_num [lineA2_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (13/10) with upper|lo1
  · right;left
    exact ⟨lineA2_23.segment (p:=(67/200)) (q:=(-(869/500))) (c:=1) (d:=(1/2)) (e:=(-(433/500))) lo upper (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]), lineA2_23.segment (p:=(67/200)) (q:=(-(869/500))) (c:=1) (d:=(-(1/2))) (e:=(-(433/500))) lo upper (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])⟩
  rcases le_total t (41/25) with upper|lo2
  · refine Profile.at_rate rowA2 (s:=lineA2_23) (t:=t) rfl ?_ ?_
    · exact Or.inl rfl
    refine lineA2_23.rate_segment lo1 upper (by norm_num [rowA2]) (by norm_num [rowA2]) ?_ ?_
    · exact lineA2_23.of_cert (z:=(1902071981419210117/1000000000000000000)) (by norm_num [rowA2]) (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
    · exact lineA2_23.of_cert (z:=(110674349991314609/50000000000000000)) (by norm_num [rowA2]) (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  right;right;right;left
  have w := lineA2_23.tail (p:=(67/200)) (q:=(-(869/500))) (c:=(-((67/200)^2+(-(869/500))^2)/(2*rowA2.A))) (d:=((67/200)/rowA2.A-1)) (e:=((-(869/500))/rowA2.A)) lo2 (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  have z := lineA2_23.tail (p:=(67/200)) (q:=(-(869/500))) (c:=(-((67/200)^2+(-(869/500))^2)/(2*rowA2.A))) (d:=((67/200)/rowA2.A-1)) (e:=((-(869/500))/rowA2.A-0)) lo2 (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  exact ⟨w,z,z,w⟩
#print axioms nearA2_23

def lineA2_30 : Line2 := ⟨(-(109/1000)),(957/1000),(-(949/1000)),(441/1000)⟩
theorem nearA2_30 : rowA2.PairOK (-(11/20)) (1/125) (83/250) (953/500) (699/500) (-(27/500)) (67/200) (-(869/500)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(109/1000)))/(-(949/1000))
  have lo : (-(549522/937997)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA2_30.xAt t := by unfold t;change X = (-(109/1000)) + (X-(-(109/1000)))/(-(949/1000))*(-(949/1000));rw [div_mul_cancel₀ _ (by norm_num : ((-(949/1000)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA2_30.yAt t := by unfold t;norm_num [lineA2_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (6/5) with upper|lo1
  · left
    exact ⟨lineA2_30.segment (p:=(-(11/20))) (q:=(1/125)) (c:=1) (d:=(1/2)) (e:=(433/500)) lo upper (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]), lineA2_30.segment (p:=(-(11/20))) (q:=(1/125)) (c:=1) (d:=0) (e:=(433/500)) lo upper (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])⟩
  rcases le_total t (151/100) with upper|lo2
  · refine Profile.at_rate rowA2 (s:=lineA2_30) (t:=t) rfl ?_ ?_
    · exact Or.inl rfl
    refine lineA2_30.rate_segment lo1 upper (by norm_num [rowA2]) (by norm_num [rowA2]) ?_ ?_
    · exact lineA2_30.of_cert (z:=(970282855666325787/500000000000000000)) (by norm_num [rowA2]) (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
    · exact lineA2_30.of_cert (z:=(559663404880558543/250000000000000000)) (by norm_num [rowA2]) (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  right;right;right;left
  have w := lineA2_30.tail (p:=(-(11/20))) (q:=(1/125)) (c:=(-((-(11/20))^2+(1/125)^2)/(2*rowA2.A))) (d:=((-(11/20))/rowA2.A-1)) (e:=((1/125)/rowA2.A)) lo2 (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  have z := lineA2_30.tail (p:=(-(11/20))) (q:=(1/125)) (c:=(-((-(11/20))^2+(1/125)^2)/(2*rowA2.A))) (d:=((-(11/20))/rowA2.A-1)) (e:=((1/125)/rowA2.A-0)) lo2 (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2]) (by norm_num [lineA2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA2])
  exact ⟨w,z,z,w⟩
#print axioms nearA2_30

def lineA2_02 : Line2 := ⟨(667/2000),(21/250),(911/500),(3/2000)⟩
theorem nearA2_02 : rowA2.PairOK (83/250) (953/500) (67/200) (-(869/500)) (699/500) (-(27/500)) (-(11/20)) (1/125) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(667/2000))/(911/500)
  have lo : (422223/536617) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(1083741/1939312)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearA2_02
end
end Piercing.Simplified

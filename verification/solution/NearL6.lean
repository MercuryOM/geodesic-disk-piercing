import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL6 : Profile := ⟨(21/50),(11/25),(897/1000),(25/14),true,true,false⟩

def lineL6_13 : Line2 := ⟨(89/200),(3/200),(7/200),(191/200)⟩
theorem nearL6_13 : rowL6.PairOK (7/5) (-(1/50)) (-(51/100)) (1/20) (17/50) (93/50) (9/25) (-(19/10)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(89/200))/(7/200)
  have lo : (-(2301/3053)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (12509/17583) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL6_13.xAt t := by unfold t;change X = (89/200) + (X-(89/200))/(7/200)*(7/200);rw [div_mul_cancel₀ _ (by norm_num : ((7/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL6_13.yAt t := by unfold t;norm_num [lineL6_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(3/10)) with upper|lo1
  · right;left
    exact ⟨lineL6_13.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=(11/25)) (e:=(-(897/1000))) lo upper (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]), lineL6_13.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=(-(11/25))) (e:=(-(897/1000))) lo upper (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL6_13.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  left
  exact ⟨lineL6_13.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=(11/25)) (e:=(897/1000)) lo2 hi (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]), lineL6_13.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=0) (e:=(897/1000)) lo2 hi (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])⟩
#print axioms nearL6_13

def lineL6_01 : Line2 := ⟨(87/100),(23/25),(47/50),(53/100)⟩
theorem nearL6_01 : rowL6.PairOK (17/50) (93/50) (7/5) (-(1/50)) (9/25) (-(19/10)) (-(51/100)) (1/20) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(87/100))/(47/50)
  have lo : (-(7484/17583)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL6_01.xAt t := by unfold t;change X = (87/100) + (X-(87/100))/(47/50)*(47/50);rw [div_mul_cancel₀ _ (by norm_num : ((47/50):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL6_01.yAt t := by unfold t;norm_num [lineL6_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (5/2) with upper|lo1
  · left
    exact ⟨lineL6_01.segment (p:=(17/50)) (q:=(93/50)) (c:=1) (d:=(11/25)) (e:=(897/1000)) lo upper (by norm_num [lineL6_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]), lineL6_01.segment (p:=(17/50)) (q:=(93/50)) (c:=1) (d:=0) (e:=(897/1000)) lo upper (by norm_num [lineL6_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])⟩
  right;right;left
  exact lineL6_01.tail (p:=(17/50)) (q:=(93/50)) (c:=(-((17/50)^2+(93/50)^2+1)/2)) (d:=(17/50)) (e:=(93/50)) lo1 (by norm_num [lineL6_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
#print axioms nearL6_01

def lineL6_12 : Line2 := ⟨(22/25),(-(24/25)),(47/50),(-(13/25))⟩
theorem nearL6_12 : rowL6.PairOK (7/5) (-(1/50)) (9/25) (-(19/10)) (17/50) (93/50) (-(51/100)) (1/20) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(22/25))/(47/50)
  have lo : (-(2997/6106)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL6_12.xAt t := by unfold t;change X = (22/25) + (X-(22/25))/(47/50)*(47/50);rw [div_mul_cancel₀ _ (by norm_num : ((47/50):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL6_12.yAt t := by unfold t;norm_num [lineL6_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t 1 with upper|lo1
  · right;left
    exact ⟨lineL6_12.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=(11/25)) (e:=(-(897/1000))) lo upper (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]), lineL6_12.segment (p:=(7/5)) (q:=(-(1/50))) (c:=1) (d:=(-(11/25))) (e:=(-(897/1000))) lo upper (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])⟩
  rcases le_total t 2 with upper|lo2
  · refine Profile.at_rate rowL6 (s:=lineL6_12) (t:=t) rfl ?_ ?_
    · exact Or.inr (by simpa using lineL6_12.band (c:=0) (d:=1) (e:=0) lo1 upper (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]))
    refine lineL6_12.rate_segment lo1 upper (by norm_num [rowL6]) (by norm_num [rowL6]) ?_ ?_
    · exact lineL6_12.of_cert (z:=(1172902382979930687/500000000000000000)) (by norm_num [rowL6]) (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
    · exact lineL6_12.of_cert (z:=(3408460062843629681/1000000000000000000)) (by norm_num [rowL6]) (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  right;right;left
  exact lineL6_12.tail (p:=(7/5)) (q:=(-(1/50))) (c:=(-((7/5)^2+(-(1/50))^2+1)/2)) (d:=(7/5)) (e:=(-(1/50))) lo2 (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
#print axioms nearL6_12

def lineL6_23 : Line2 := ⟨(-(3/40)),(-(37/40)),(-(39/40)),(-(87/200))⟩
theorem nearL6_23 : rowL6.PairOK (9/25) (-(19/10)) (-(51/100)) (1/20) (17/50) (93/50) (7/5) (-(1/50)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(3/40)))/(-(39/40))
  have lo : (-(4637/9159)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL6_23.xAt t := by unfold t;change X = (-(3/40)) + (X-(-(3/40)))/(-(39/40))*(-(39/40));rw [div_mul_cancel₀ _ (by norm_num : ((-(39/40)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL6_23.yAt t := by unfold t;norm_num [lineL6_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (6/5) with upper|lo1
  · right;left
    exact ⟨lineL6_23.segment (p:=(9/25)) (q:=(-(19/10))) (c:=1) (d:=(11/25)) (e:=(-(897/1000))) lo upper (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]), lineL6_23.segment (p:=(9/25)) (q:=(-(19/10))) (c:=1) (d:=(-(11/25))) (e:=(-(897/1000))) lo upper (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])⟩
  rcases le_total t (17/10) with upper|lo2
  · right;right;right;right;right;left
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · simpa using lineL6_23.band (c:=0) (d:=-1) (e:=0) lo1 upper (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
    · simpa using lineL6_23.band (c:=0) (d:=0) (e:=-1) lo1 upper (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
    · exact lineL6_23.segment (p:=(9/25)) (q:=(-(19/10))) (c:=1) (d:=0) (e:=(-(897/1000))) lo1 upper (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
    · exact lineL6_23.segment (p:=(9/25)) (q:=(-(19/10))) (c:=1) (d:=0.13) (e:=(-0.991)) lo1 upper (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  right;right;right;left
  have w := lineL6_23.tail (p:=(9/25)) (q:=(-(19/10))) (c:=(-((9/25)^2+(-(19/10))^2)/(2*rowL6.A))) (d:=((9/25)/rowL6.A-1)) (e:=((-(19/10))/rowL6.A)) lo2 (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  have z := lineL6_23.tail (p:=(9/25)) (q:=(-(19/10))) (c:=(-((9/25)^2+(-(19/10))^2)/(2*rowL6.A))) (d:=((9/25)/rowL6.A-1)) (e:=((-(19/10))/rowL6.A-0)) lo2 (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  exact ⟨w,z,z,w⟩
#print axioms nearL6_23

def lineL6_30 : Line2 := ⟨(-(17/200)),(191/200),(-(181/200)),(17/40)⟩
theorem nearL6_30 : rowL6.PairOK (-(51/100)) (1/20) (17/50) (93/50) (7/5) (-(1/50)) (9/25) (-(19/10)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(17/200)))/(-(181/200))
  have lo : (-(10781/17583)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL6_30.xAt t := by unfold t;change X = (-(17/200)) + (X-(-(17/200)))/(-(181/200))*(-(181/200));rw [div_mul_cancel₀ _ (by norm_num : ((-(181/200)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL6_30.yAt t := by unfold t;norm_num [lineL6_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (73/50) with upper|lo1
  · left
    exact ⟨lineL6_30.segment (p:=(-(51/100))) (q:=(1/20)) (c:=1) (d:=(11/25)) (e:=(897/1000)) lo upper (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]), lineL6_30.segment (p:=(-(51/100))) (q:=(1/20)) (c:=1) (d:=0) (e:=(897/1000)) lo upper (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])⟩
  right;right;right;left
  have w := lineL6_30.tail (p:=(-(51/100))) (q:=(1/20)) (c:=(-((-(51/100))^2+(1/20)^2)/(2*rowL6.A))) (d:=((-(51/100))/rowL6.A-1)) (e:=((1/20)/rowL6.A)) lo1 (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  have z := lineL6_30.tail (p:=(-(51/100))) (q:=(1/20)) (c:=(-((-(51/100))^2+(1/20)^2)/(2*rowL6.A))) (d:=((-(51/100))/rowL6.A-1)) (e:=((1/20)/rowL6.A-0)) lo1 (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6]) (by norm_num [lineL6_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL6])
  exact ⟨w,z,z,w⟩
#print axioms nearL6_30

def lineL6_02 : Line2 := ⟨(7/20),(-(1/50)),(47/25),(1/100)⟩
theorem nearL6_02 : rowL6.PairOK (17/50) (93/50) (9/25) (-(19/10)) (7/5) (-(1/50)) (-(51/100)) (1/20) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(7/20))/(47/25)
  have lo : (4650/5387) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(608/987)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL6_02
end
end Piercing.Simplified

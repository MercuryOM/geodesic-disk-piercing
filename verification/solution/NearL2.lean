import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL2 : Profile := ⟨(1/5),(27/100),(481/500),(100/73),false,true,false⟩

def lineL2_13 : Line2 := ⟨(107/200),(1/100),(-(3/100)),(39/40)⟩
theorem nearL2_13 : rowL2.PairOK (151/100) (1/25) (-(11/25)) (-(1/50)) (11/25) (93/50) (13/25) (-(189/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(107/200))/(-(3/100))
  have lo : (-(26587/37041)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (6200/9033) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL2_13.xAt t := by unfold t;change X = (107/200) + (X-(107/200))/(-(3/100))*(-(3/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(3/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL2_13.yAt t := by unfold t;norm_num [lineL2_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(1/5)) with upper|lo1
  · right;left
    exact ⟨lineL2_13.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=(27/100)) (e:=(-(481/500))) lo upper (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]), lineL2_13.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=(-(27/100))) (e:=(-(481/500))) lo upper (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])⟩
  rcases le_total t (1/5) with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL2_13.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
  left
  exact ⟨lineL2_13.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=(27/100)) (e:=(481/500)) lo2 hi (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]), lineL2_13.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=(-(27/100))) (e:=(481/500)) lo2 hi (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])⟩
#print axioms nearL2_13

def lineL2_01 : Line2 := ⟨(39/40),(19/20),(91/100),(107/200)⟩
theorem nearL2_01 : rowL2.PairOK (11/25) (93/50) (151/100) (1/25) (13/25) (-(189/100)) (-(11/25)) (-(1/50)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(39/40))/(91/100)
  have lo : (-(1524/3011)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL2_01.xAt t := by unfold t;change X = (39/40) + (X-(39/40))/(91/100)*(91/100);rw [div_mul_cancel₀ _ (by norm_num : ((91/100):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL2_01.yAt t := by unfold t;norm_num [lineL2_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (8/5) with upper|lo1
  · left
    exact ⟨lineL2_01.segment (p:=(11/25)) (q:=(93/50)) (c:=1) (d:=(27/100)) (e:=(481/500)) lo upper (by norm_num [lineL2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]), lineL2_01.segment (p:=(11/25)) (q:=(93/50)) (c:=1) (d:=(-(27/100))) (e:=(481/500)) lo upper (by norm_num [lineL2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])⟩
  right;right;left
  exact lineL2_01.tail (p:=(11/25)) (q:=(93/50)) (c:=(-((11/25)^2+(93/50)^2+1)/2)) (d:=(11/25)) (e:=(93/50)) lo1 (by norm_num [lineL2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
#print axioms nearL2_01

def lineL2_12 : Line2 := ⟨(203/200),(-(37/40)),(193/200),(-(99/200))⟩
theorem nearL2_12 : rowL2.PairOK (151/100) (1/25) (13/25) (-(189/100)) (11/25) (93/50) (-(11/25)) (-(1/50)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(203/200))/(193/200)
  have lo : (-(5866/12347)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL2_12.xAt t := by unfold t;change X = (203/200) + (X-(203/200))/(193/200)*(193/200);rw [div_mul_cancel₀ _ (by norm_num : ((193/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL2_12.yAt t := by unfold t;norm_num [lineL2_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (7/5) with upper|lo1
  · right;left
    exact ⟨lineL2_12.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=(27/100)) (e:=(-(481/500))) lo upper (by norm_num [lineL2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]), lineL2_12.segment (p:=(151/100)) (q:=(1/25)) (c:=1) (d:=(-(27/100))) (e:=(-(481/500))) lo upper (by norm_num [lineL2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])⟩
  right;right;left
  exact lineL2_12.tail (p:=(151/100)) (q:=(1/25)) (c:=(-((151/100)^2+(1/25)^2+1)/2)) (d:=(151/100)) (e:=(1/25)) lo1 (by norm_num [lineL2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
#print axioms nearL2_12

def lineL2_23 : Line2 := ⟨(1/25),(-(191/200)),(-(187/200)),(-(12/25))⟩
theorem nearL2_23 : rowL2.PairOK (13/25) (-(189/100)) (-(11/25)) (-(1/50)) (11/25) (93/50) (151/100) (1/25) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1/25))/(-(187/200))
  have lo : (-(6821/12347)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL2_23.xAt t := by unfold t;change X = (1/25) + (X-(1/25))/(-(187/200))*(-(187/200));rw [div_mul_cancel₀ _ (by norm_num : ((-(187/200)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL2_23.yAt t := by unfold t;norm_num [lineL2_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (49/25) with upper|lo1
  · right;left
    exact ⟨lineL2_23.segment (p:=(13/25)) (q:=(-(189/100))) (c:=1) (d:=(27/100)) (e:=(-(481/500))) lo upper (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]), lineL2_23.segment (p:=(13/25)) (q:=(-(189/100))) (c:=1) (d:=(-(27/100))) (e:=(-(481/500))) lo upper (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])⟩
  right;right;right;left
  have w := lineL2_23.tail (p:=(13/25)) (q:=(-(189/100))) (c:=(-((13/25)^2+(-(189/100))^2)/(2*rowL2.A))) (d:=((13/25)/rowL2.A-1)) (e:=((-(189/100))/rowL2.A)) lo1 (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
  have z := lineL2_23.tail (p:=(13/25)) (q:=(-(189/100))) (c:=(-((13/25)^2+(-(189/100))^2)/(2*rowL2.A))) (d:=((13/25)/rowL2.A-1)) (e:=((-(189/100))/rowL2.A-0)) lo1 (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
  exact ⟨w,z,z,w⟩
#print axioms nearL2_23

def lineL2_30 : Line2 := ⟨0,(23/25),(-(47/50)),(11/25)⟩
theorem nearL2_30 : rowL2.PairOK (-(11/25)) (-(1/50)) (11/25) (93/50) (151/100) (1/25) (13/25) (-(189/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-0)/(-(47/50))
  have lo : (-(6591/12044)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL2_30.xAt t := by unfold t;change X = 0 + (X-0)/(-(47/50))*(-(47/50));rw [div_mul_cancel₀ _ (by norm_num : ((-(47/50)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL2_30.yAt t := by unfold t;norm_num [lineL2_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (9/5) with upper|lo1
  · left
    exact ⟨lineL2_30.segment (p:=(-(11/25))) (q:=(-(1/50))) (c:=1) (d:=(27/100)) (e:=(481/500)) lo upper (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]), lineL2_30.segment (p:=(-(11/25))) (q:=(-(1/50))) (c:=1) (d:=(-(27/100))) (e:=(481/500)) lo upper (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])⟩
  right;right;right;left
  have w := lineL2_30.tail (p:=(-(11/25))) (q:=(-(1/50))) (c:=(-((-(11/25))^2+(-(1/50))^2)/(2*rowL2.A))) (d:=((-(11/25))/rowL2.A-1)) (e:=((-(1/50))/rowL2.A)) lo1 (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
  have z := lineL2_30.tail (p:=(-(11/25))) (q:=(-(1/50))) (c:=(-((-(11/25))^2+(-(1/50))^2)/(2*rowL2.A))) (d:=((-(11/25))/rowL2.A-1)) (e:=((-(1/50))/rowL2.A-0)) lo1 (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2]) (by norm_num [lineL2_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL2])
  exact ⟨w,z,z,w⟩
#print axioms nearL2_30

def lineL2_02 : Line2 := ⟨(12/25),(-(3/200)),(15/8),(1/25)⟩
theorem nearL2_02 : rowL2.PairOK (11/25) (93/50) (13/25) (-(189/100)) (151/100) (1/25) (-(11/25)) (-(1/50)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(12/25))/(15/8)
  have lo : (6677/8626) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(24533/38669)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL2_02
end
end Piercing.Simplified

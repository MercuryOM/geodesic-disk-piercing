import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL0 : Profile := ⟨0,(11/100),(993/1000),(100/89),false,true,false⟩

def lineL0_13 : Line2 := ⟨(23/40),(19/200),(-(7/40)),(193/200)⟩
theorem nearL0_13 : rowL0.PairOK (77/50) (27/100) (-(39/100)) (-(2/25)) (43/100) (167/100) (69/100) (-(51/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(23/40))/(-(7/40))
  have lo : (-(4512/5201)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (15398/30905) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL0_13.xAt t := by unfold t;change X = (23/40) + (X-(23/40))/(-(7/40))*(-(7/40));rw [div_mul_cancel₀ _ (by norm_num : ((-(7/40)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL0_13.yAt t := by unfold t;norm_num [lineL0_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(17/100)) with upper|lo1
  · right;left
    exact ⟨lineL0_13.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=(11/100)) (e:=(-(993/1000))) lo upper (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]), lineL0_13.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=(-(11/100))) (e:=(-(993/1000))) lo upper (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL0_13.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
  left
  exact ⟨lineL0_13.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=(11/100)) (e:=(993/1000)) lo2 hi (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]), lineL0_13.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=(-(11/100))) (e:=(993/1000)) lo2 hi (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])⟩
#print axioms nearL0_13

def lineL0_01 : Line2 := ⟨(197/200),(97/100),(7/10),(111/200)⟩
theorem nearL0_01 : rowL0.PairOK (43/100) (167/100) (77/50) (27/100) (69/100) (-(51/25)) (-(39/100)) (-(2/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(197/200))/(7/10)
  have lo : (-(21951/30905)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL0_01.xAt t := by unfold t;change X = (197/200) + (X-(197/200))/(7/10)*(7/10);rw [div_mul_cancel₀ _ (by norm_num : ((7/10):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL0_01.yAt t := by unfold t;norm_num [lineL0_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (13/5) with upper|lo1
  · left
    exact ⟨lineL0_01.segment (p:=(43/100)) (q:=(167/100)) (c:=1) (d:=(11/100)) (e:=(993/1000)) lo upper (by norm_num [lineL0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]), lineL0_01.segment (p:=(43/100)) (q:=(167/100)) (c:=1) (d:=(-(11/100))) (e:=(993/1000)) lo upper (by norm_num [lineL0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])⟩
  right;right;left
  exact lineL0_01.tail (p:=(43/100)) (q:=(167/100)) (c:=(-((43/100)^2+(167/100)^2+1)/2)) (d:=(43/100)) (e:=(167/100)) lo1 (by norm_num [lineL0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
#print axioms nearL0_01

def lineL0_12 : Line2 := ⟨(223/200),(-(177/200)),(231/200),(-(17/40))⟩
theorem nearL0_12 : rowL0.PairOK (77/50) (27/100) (69/100) (-(51/25)) (43/100) (167/100) (-(39/100)) (-(2/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(223/200))/(231/200)
  have lo : (-(1748/5201)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL0_12.xAt t := by unfold t;change X = (223/200) + (X-(223/200))/(231/200)*(231/200);rw [div_mul_cancel₀ _ (by norm_num : ((231/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL0_12.yAt t := by unfold t;norm_num [lineL0_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (73/50) with upper|lo1
  · right;left
    exact ⟨lineL0_12.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=(11/100)) (e:=(-(993/1000))) lo upper (by norm_num [lineL0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]), lineL0_12.segment (p:=(77/50)) (q:=(27/100)) (c:=1) (d:=(-(11/100))) (e:=(-(993/1000))) lo upper (by norm_num [lineL0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])⟩
  right;right;left
  exact lineL0_12.tail (p:=(77/50)) (q:=(27/100)) (c:=(-((77/50)^2+(27/100)^2+1)/2)) (d:=(77/50)) (e:=(27/100)) lo1 (by norm_num [lineL0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
#print axioms nearL0_12

def lineL0_23 : Line2 := ⟨(3/20),(-(53/50)),(-(49/50)),(-(27/50))⟩
theorem nearL0_23 : rowL0.PairOK (69/100) (-(51/25)) (-(39/100)) (-(2/25)) (43/100) (167/100) (77/50) (27/100) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(3/20))/(-(49/50))
  have lo : (-(12245/20804)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL0_23.xAt t := by unfold t;change X = (3/20) + (X-(3/20))/(-(49/50))*(-(49/50));rw [div_mul_cancel₀ _ (by norm_num : ((-(49/50)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL0_23.yAt t := by unfold t;norm_num [lineL0_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (23/10) with upper|lo1
  · right;left
    exact ⟨lineL0_23.segment (p:=(69/100)) (q:=(-(51/25))) (c:=1) (d:=(11/100)) (e:=(-(993/1000))) lo upper (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]), lineL0_23.segment (p:=(69/100)) (q:=(-(51/25))) (c:=1) (d:=(-(11/100))) (e:=(-(993/1000))) lo upper (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])⟩
  right;right;right;left
  have w := lineL0_23.tail (p:=(69/100)) (q:=(-(51/25))) (c:=(-((69/100)^2+(-(51/25))^2)/(2*rowL0.A))) (d:=((69/100)/rowL0.A-1)) (e:=((-(51/25))/rowL0.A)) lo1 (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
  have z := lineL0_23.tail (p:=(69/100)) (q:=(-(51/25))) (c:=(-((69/100)^2+(-(51/25))^2)/(2*rowL0.A))) (d:=((69/100)/rowL0.A-1)) (e:=((-(51/25))/rowL0.A-0)) lo1 (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
  exact ⟨w,z,z,w⟩
#print axioms nearL0_23

def lineL0_30 : Line2 := ⟨(1/50),(159/200),(-(7/8)),(41/100)⟩
theorem nearL0_30 : rowL0.PairOK (-(39/100)) (-(2/25)) (43/100) (167/100) (77/50) (27/100) (69/100) (-(51/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1/50))/(-(7/8))
  have lo : (-(16523/30905)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL0_30.xAt t := by unfold t;change X = (1/50) + (X-(1/50))/(-(7/8))*(-(7/8));rw [div_mul_cancel₀ _ (by norm_num : ((-(7/8)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL0_30.yAt t := by unfold t;norm_num [lineL0_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (11/5) with upper|lo1
  · left
    exact ⟨lineL0_30.segment (p:=(-(39/100))) (q:=(-(2/25))) (c:=1) (d:=(11/100)) (e:=(993/1000)) lo upper (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]), lineL0_30.segment (p:=(-(39/100))) (q:=(-(2/25))) (c:=1) (d:=(-(11/100))) (e:=(993/1000)) lo upper (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])⟩
  right;right;right;left
  have w := lineL0_30.tail (p:=(-(39/100))) (q:=(-(2/25))) (c:=(-((-(39/100))^2+(-(2/25))^2)/(2*rowL0.A))) (d:=((-(39/100))/rowL0.A-1)) (e:=((-(2/25))/rowL0.A)) lo1 (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
  have z := lineL0_30.tail (p:=(-(39/100))) (q:=(-(2/25))) (c:=(-((-(39/100))^2+(-(2/25))^2)/(2*rowL0.A))) (d:=((-(39/100))/rowL0.A-1)) (e:=((-(2/25))/rowL0.A-0)) lo1 (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0]) (by norm_num [lineL0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL0])
  exact ⟨w,z,z,w⟩
#print axioms nearL0_30

def lineL0_02 : Line2 := ⟨(14/25),(-(37/200)),(371/200),(13/100)⟩
theorem nearL0_02 : rowL0.PairOK (43/100) (167/100) (69/100) (-(51/25)) (77/50) (27/100) (-(39/100)) (-(2/25)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(14/25))/(371/200)
  have lo : (6361/8743) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(22905/37541)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL0_02
end
end Piercing.Simplified

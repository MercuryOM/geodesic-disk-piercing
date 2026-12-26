import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL3 : Profile := ⟨(27/100),(31/100),(19/20),(100/69),true,true,false⟩

def lineL3_13 : Line2 := ⟨(111/200),(1/200),(7/200),(193/200)⟩
theorem nearL3_13 : rowL3.PairOK (38/25) (-(3/100)) (-(41/100)) (1/25) (43/100) (9/5) (21/50) (-(19/10)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(111/200))/(7/200)
  have lo : (-(2468/3351)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (5763/8639) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL3_13.xAt t := by unfold t;change X = (111/200) + (X-(111/200))/(7/200)*(7/200);rw [div_mul_cancel₀ _ (by norm_num : ((7/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL3_13.yAt t := by unfold t;norm_num [lineL3_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(1/5)) with upper|lo1
  · right;left
    exact ⟨lineL3_13.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=(31/100)) (e:=(-(19/20))) lo upper (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]), lineL3_13.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=(-(31/100))) (e:=(-(19/20))) lo upper (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL3_13.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
  left
  exact ⟨lineL3_13.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=(31/100)) (e:=(19/20)) lo2 hi (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]), lineL3_13.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=0) (e:=(19/20)) lo2 hi (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])⟩
#print axioms nearL3_13

def lineL3_01 : Line2 := ⟨(39/40),(177/200),(183/200),(109/200)⟩
theorem nearL3_01 : rowL3.PairOK (43/100) (9/5) (38/25) (-(3/100)) (21/50) (-(19/10)) (-(41/100)) (1/25) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(39/40))/(183/200)
  have lo : (-(3745/8639)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL3_01.xAt t := by unfold t;change X = (39/40) + (X-(39/40))/(183/200)*(183/200);rw [div_mul_cancel₀ _ (by norm_num : ((183/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL3_01.yAt t := by unfold t;norm_num [lineL3_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (23/10) with upper|lo1
  · left
    exact ⟨lineL3_01.segment (p:=(43/100)) (q:=(9/5)) (c:=1) (d:=(31/100)) (e:=(19/20)) lo upper (by norm_num [lineL3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]), lineL3_01.segment (p:=(43/100)) (q:=(9/5)) (c:=1) (d:=0) (e:=(19/20)) lo upper (by norm_num [lineL3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])⟩
  right;right;left
  exact lineL3_01.tail (p:=(43/100)) (q:=(9/5)) (c:=(-((43/100)^2+(9/5)^2+1)/2)) (d:=(43/100)) (e:=(9/5)) lo1 (by norm_num [lineL3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
#print axioms nearL3_01

def lineL3_12 : Line2 := ⟨(97/100),(-(193/200)),(187/200),(-(11/20))⟩
theorem nearL3_12 : rowL3.PairOK (38/25) (-(3/100)) (21/50) (-(19/10)) (43/100) (9/5) (-(41/100)) (1/25) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(97/100))/(187/200)
  have lo : (-(17377/36861)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL3_12.xAt t := by unfold t;change X = (97/100) + (X-(97/100))/(187/200)*(187/200);rw [div_mul_cancel₀ _ (by norm_num : ((187/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL3_12.yAt t := by unfold t;norm_num [lineL3_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (3/2) with upper|lo1
  · right;left
    exact ⟨lineL3_12.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=(31/100)) (e:=(-(19/20))) lo upper (by norm_num [lineL3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]), lineL3_12.segment (p:=(38/25)) (q:=(-(3/100))) (c:=1) (d:=(-(31/100))) (e:=(-(19/20))) lo upper (by norm_num [lineL3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])⟩
  right;right;left
  exact lineL3_12.tail (p:=(38/25)) (q:=(-(3/100))) (c:=(-((38/25)^2+(-(3/100))^2+1)/2)) (d:=(38/25)) (e:=(-(3/100))) lo1 (by norm_num [lineL3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
#print axioms nearL3_12

def lineL3_23 : Line2 := ⟨(1/200),(-(93/100)),(-(97/100)),(-(83/200))⟩
theorem nearL3_23 : rowL3.PairOK (21/50) (-(19/10)) (-(41/100)) (1/25) (43/100) (9/5) (38/25) (-(3/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1/200))/(-(97/100))
  have lo : (-(1811/3351)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL3_23.xAt t := by unfold t;change X = (1/200) + (X-(1/200))/(-(97/100))*(-(97/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(97/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL3_23.yAt t := by unfold t;norm_num [lineL3_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (8/5) with upper|lo1
  · right;left
    exact ⟨lineL3_23.segment (p:=(21/50)) (q:=(-(19/10))) (c:=1) (d:=(31/100)) (e:=(-(19/20))) lo upper (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]), lineL3_23.segment (p:=(21/50)) (q:=(-(19/10))) (c:=1) (d:=(-(31/100))) (e:=(-(19/20))) lo upper (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])⟩
  rcases le_total t 2 with upper|lo2
  · right;right;right;right;right;left
    refine ⟨rfl,rfl,?_,?_,?_,?_⟩
    · simpa using lineL3_23.band (c:=0) (d:=-1) (e:=0) lo1 upper (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
    · simpa using lineL3_23.band (c:=0) (d:=0) (e:=-1) lo1 upper (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
    · exact lineL3_23.segment (p:=(21/50)) (q:=(-(19/10))) (c:=1) (d:=0) (e:=(-(19/20))) lo1 upper (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
    · exact lineL3_23.segment (p:=(21/50)) (q:=(-(19/10))) (c:=1) (d:=0.13) (e:=(-0.991)) lo1 upper (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
  right;right;right;left
  have w := lineL3_23.tail (p:=(21/50)) (q:=(-(19/10))) (c:=(-((21/50)^2+(-(19/10))^2)/(2*rowL3.A))) (d:=((21/50)/rowL3.A-1)) (e:=((-(19/10))/rowL3.A)) lo2 (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
  have z := lineL3_23.tail (p:=(21/50)) (q:=(-(19/10))) (c:=(-((21/50)^2+(-(19/10))^2)/(2*rowL3.A))) (d:=((21/50)/rowL3.A-1)) (e:=((-(19/10))/rowL3.A-0)) lo2 (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
  exact ⟨w,z,z,w⟩
#print axioms nearL3_23

def lineL3_30 : Line2 := ⟨(1/100),(23/25),(-(22/25)),(21/50)⟩
theorem nearL3_30 : rowL3.PairOK (-(41/100)) (1/25) (43/100) (9/5) (38/25) (-(3/100)) (21/50) (-(19/10)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1/100))/(-(22/25))
  have lo : (-(11159/17278)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL3_30.xAt t := by unfold t;change X = (1/100) + (X-(1/100))/(-(22/25))*(-(22/25));rw [div_mul_cancel₀ _ (by norm_num : ((-(22/25)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL3_30.yAt t := by unfold t;norm_num [lineL3_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (19/10) with upper|lo1
  · left
    exact ⟨lineL3_30.segment (p:=(-(41/100))) (q:=(1/25)) (c:=1) (d:=(31/100)) (e:=(19/20)) lo upper (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]), lineL3_30.segment (p:=(-(41/100))) (q:=(1/25)) (c:=1) (d:=0) (e:=(19/20)) lo upper (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])⟩
  right;right;right;left
  have w := lineL3_30.tail (p:=(-(41/100))) (q:=(1/25)) (c:=(-((-(41/100))^2+(1/25)^2)/(2*rowL3.A))) (d:=((-(41/100))/rowL3.A-1)) (e:=((1/25)/rowL3.A)) lo1 (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
  have z := lineL3_30.tail (p:=(-(41/100))) (q:=(1/25)) (c:=(-((-(41/100))^2+(1/25)^2)/(2*rowL3.A))) (d:=((-(41/100))/rowL3.A-1)) (e:=((1/25)/rowL3.A-0)) lo1 (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3]) (by norm_num [lineL3_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL3])
  exact ⟨w,z,z,w⟩
#print axioms nearL3_30

def lineL3_02 : Line2 := ⟨(17/40),(-(1/20)),(37/20),(-(1/200))⟩
theorem nearL3_02 : rowL3.PairOK (43/100) (9/5) (21/50) (-(19/10)) (38/25) (-(3/100)) (-(41/100)) (1/25) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(17/40))/(37/20)
  have lo : (6793/7726) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(2021/3683)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL3_02
end
end Piercing.Simplified

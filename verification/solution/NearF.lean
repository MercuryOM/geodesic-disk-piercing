import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowF : Profile := ⟨0,0,(2357/2500),(2093/1000),false,false,true⟩

def lineF_13 : Line2 := ⟨(481/2000),(163/2000),(-(149/2000)),(2087/2000)⟩
theorem nearF_13 : rowF.PairOK (321/250) (39/250) (-(803/1000)) (7/1000) (-(47/200)) (431/200) (77/250) (-(731/250)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(481/2000))/(-(149/2000))
  have lo : (-(992893/785317)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (857765/1099561) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineF_13.xAt t := by unfold t;change X = (481/2000) + (X-(481/2000))/(-(149/2000))*(-(149/2000));rw [div_mul_cancel₀ _ (by norm_num : ((-(149/2000)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineF_13.yAt t := by unfold t;norm_num [lineF_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(2/25)) with upper|lo1
  · right;left
    exact ⟨lineF_13.segment (p:=(321/250)) (q:=(39/250)) (c:=1) (d:=(1/4)) (e:=(-(2357/2500))) lo upper (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_13.segment (p:=(321/250)) (q:=(39/250)) (c:=1) (d:=(1/3)) (e:=(-(2357/2500))) lo upper (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
  left
  exact ⟨lineF_13.segment (p:=(321/250)) (q:=(39/250)) (c:=1) (d:=(1/4)) (e:=(2357/2500)) lo1 hi (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_13.segment (p:=(321/250)) (q:=(39/250)) (c:=1) (d:=(1/3)) (e:=(2357/2500)) lo1 hi (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
#print axioms nearF_13

def lineF_01 : Line2 := ⟨(1049/2000),(2311/2000),(1999/2000),(1519/2000)⟩
theorem nearF_01 : rowF.PairOK (-(47/200)) (431/200) (321/250) (39/250) (77/250) (-(731/250)) (-(803/1000)) (7/1000) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1049/2000))/(1999/2000)
  have lo : (-(376367/1099561)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineF_01.xAt t := by unfold t;change X = (1049/2000) + (X-(1049/2000))/(1999/2000)*(1999/2000);rw [div_mul_cancel₀ _ (by norm_num : ((1999/2000):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineF_01.yAt t := by unfold t;norm_num [lineF_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (29/5) with upper|lo1
  · left
    exact ⟨lineF_01.segment (p:=(-(47/200))) (q:=(431/200)) (c:=1) (d:=(1/4)) (e:=(2357/2500)) lo upper (by norm_num [lineF_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_01.segment (p:=(-(47/200))) (q:=(431/200)) (c:=1) (d:=(1/3)) (e:=(2357/2500)) lo upper (by norm_num [lineF_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
  right;right;left
  exact lineF_01.tail (p:=(-(47/200))) (q:=(431/200)) (c:=(-((-(47/200))^2+(431/200)^2+1)/2)) (d:=(-(47/200))) (e:=(431/200)) lo1 (by norm_num [lineF_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])
#print axioms nearF_01

def lineF_12 : Line2 := ⟨(199/250),(-(173/125)),(77/50),(-(61/125))⟩
theorem nearF_12 : rowF.PairOK (321/250) (39/250) (77/250) (-(731/250)) (-(47/200)) (431/200) (-(803/1000)) (7/1000) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(199/250))/(77/50)
  have lo : (-(940969/3141268)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineF_12.xAt t := by unfold t;change X = (199/250) + (X-(199/250))/(77/50)*(77/50);rw [div_mul_cancel₀ _ (by norm_num : ((77/50):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineF_12.yAt t := by unfold t;norm_num [lineF_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (143/50) with upper|lo1
  · right;left
    exact ⟨lineF_12.segment (p:=(321/250)) (q:=(39/250)) (c:=1) (d:=(1/4)) (e:=(-(2357/2500))) lo upper (by norm_num [lineF_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_12.segment (p:=(321/250)) (q:=(39/250)) (c:=1) (d:=(1/3)) (e:=(-(2357/2500))) lo upper (by norm_num [lineF_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
  right;right;left
  exact lineF_12.tail (p:=(321/250)) (q:=(39/250)) (c:=(-((321/250)^2+(39/250)^2+1)/2)) (d:=(321/250)) (e:=(39/250)) lo1 (by norm_num [lineF_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])
#print axioms nearF_12

def lineF_23 : Line2 := ⟨(-(99/400)),(-(2917/2000)),(-(2931/2000)),(-(1111/2000))⟩
theorem nearF_23 : rowF.PairOK (77/250) (-(731/250)) (-(803/1000)) (7/1000) (-(47/200)) (431/200) (321/250) (39/250) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(99/400)))/(-(2931/2000))
  have lo : (-(311979/785317)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineF_23.xAt t := by unfold t;change X = (-(99/400)) + (X-(-(99/400)))/(-(2931/2000))*(-(2931/2000));rw [div_mul_cancel₀ _ (by norm_num : ((-(2931/2000)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineF_23.yAt t := by unfold t;norm_num [lineF_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (11/10) with upper|lo1
  · right;left
    exact ⟨lineF_23.segment (p:=(77/250)) (q:=(-(731/250))) (c:=1) (d:=(1/4)) (e:=(-(2357/2500))) lo upper (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_23.segment (p:=(77/250)) (q:=(-(731/250))) (c:=1) (d:=(1/3)) (e:=(-(2357/2500))) lo upper (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
  right;right;right;left
  exact ⟨lineF_23.tail (p:=(77/250)) (q:=(-(731/250))) (c:=(-((77/250)^2+(-(731/250))^2)/(2*rowF.A))) (d:=((77/250)/rowF.A-1)) (e:=((-(731/250))/rowF.A)) lo1 (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_23.tail (p:=(77/250)) (q:=(-(731/250))) (c:=(-((77/250)^2+(-(731/250))^2)/(2*rowF.A))) (d:=((77/250)/rowF.A-0.956)) (e:=((-(731/250))/rowF.A-0.292)) lo1 (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_23.tail (p:=(77/250)) (q:=(-(731/250))) (c:=(-((77/250)^2+(-(731/250))^2)/(2*rowF.A))) (d:=((77/250)/rowF.A-1)) (e:=((-(731/250))/rowF.A-0.292)) lo1 (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_23.tail (p:=(77/250)) (q:=(-(731/250))) (c:=(-((77/250)^2+(-(731/250))^2)/(2*rowF.A))) (d:=((77/250)/rowF.A-0.956)) (e:=((-(731/250))/rowF.A)) lo1 (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
#print axioms nearF_23

def lineF_30 : Line2 := ⟨(-(519/1000)),(1081/1000),(-(537/500)),(71/250)⟩
theorem nearF_30 : rowF.PairOK (-(803/1000)) (7/1000) (-(47/200)) (431/200) (321/250) (39/250) (77/250) (-(731/250)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(519/1000)))/(-(537/500))
  have lo : (-(1436151/2199122)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineF_30.xAt t := by unfold t;change X = (-(519/1000)) + (X-(-(519/1000)))/(-(537/500))*(-(537/500));rw [div_mul_cancel₀ _ (by norm_num : ((-(537/500)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineF_30.yAt t := by unfold t;norm_num [lineF_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (11/10) with upper|lo1
  · left
    exact ⟨lineF_30.segment (p:=(-(803/1000))) (q:=(7/1000)) (c:=1) (d:=(1/4)) (e:=(2357/2500)) lo upper (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_30.segment (p:=(-(803/1000))) (q:=(7/1000)) (c:=1) (d:=(1/3)) (e:=(2357/2500)) lo upper (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
  right;right;right;left
  exact ⟨lineF_30.tail (p:=(-(803/1000))) (q:=(7/1000)) (c:=(-((-(803/1000))^2+(7/1000)^2)/(2*rowF.A))) (d:=((-(803/1000))/rowF.A-1)) (e:=((7/1000)/rowF.A)) lo1 (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_30.tail (p:=(-(803/1000))) (q:=(7/1000)) (c:=(-((-(803/1000))^2+(7/1000)^2)/(2*rowF.A))) (d:=((-(803/1000))/rowF.A-0.956)) (e:=((7/1000)/rowF.A-0.292)) lo1 (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_30.tail (p:=(-(803/1000))) (q:=(7/1000)) (c:=(-((-(803/1000))^2+(7/1000)^2)/(2*rowF.A))) (d:=((-(803/1000))/rowF.A-1)) (e:=((7/1000)/rowF.A-0.292)) lo1 (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]), lineF_30.tail (p:=(-(803/1000))) (q:=(7/1000)) (c:=(-((-(803/1000))^2+(7/1000)^2)/(2*rowF.A))) (d:=((-(803/1000))/rowF.A-0.956)) (e:=((7/1000)/rowF.A)) lo1 (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF]) (by norm_num [lineF_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowF])⟩
#print axioms nearF_30

def lineF_02 : Line2 := ⟨(73/2000),(-(769/2000)),(5079/2000),(543/2000)⟩
theorem nearF_02 : rowF.PairOK (-(47/200)) (431/200) (77/250) (-(731/250)) (321/250) (39/250) (-(803/1000)) (7/1000) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(73/2000))/(5079/2000)
  have lo : (83305/59577) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(584297/828693)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearF_02
end
end Piercing.Simplified

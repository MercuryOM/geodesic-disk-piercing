import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowL1 : Profile := ⟨(11/100),(1/5),(979/1000),(5/4),false,true,false⟩

def lineL1_13 : Line2 := ⟨(57/100),(1/25),(-(11/100)),(97/100)⟩
theorem nearL1_13 : rowL1.PairOK (77/50) (3/20) (-(2/5)) (-(7/100)) (41/100) (7/4) (61/100) (-2) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(57/100))/(-(11/100))
  have lo : (-(16051/19832)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (19967/33526) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL1_13.xAt t := by unfold t;change X = (57/100) + (X-(57/100))/(-(11/100))*(-(11/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(11/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL1_13.yAt t := by unfold t;norm_num [lineL1_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(1/5)) with upper|lo1
  · right;left
    exact ⟨lineL1_13.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=(1/5)) (e:=(-(979/1000))) lo upper (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]), lineL1_13.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=(-(1/5))) (e:=(-(979/1000))) lo upper (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])⟩
  rcases le_total t (1/10) with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineL1_13.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
  left
  exact ⟨lineL1_13.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=(1/5)) (e:=(979/1000)) lo2 hi (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]), lineL1_13.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=(-(1/5))) (e:=(979/1000)) lo2 hi (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])⟩
#print axioms nearL1_13

def lineL1_01 : Line2 := ⟨(39/40),(19/20),(4/5),(113/200)⟩
theorem nearL1_01 : rowL1.PairOK (41/100) (7/4) (77/50) (3/20) (61/100) (-2) (-(2/5)) (-(7/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(39/40))/(4/5)
  have lo : (-(9859/16763)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL1_01.xAt t := by unfold t;change X = (39/40) + (X-(39/40))/(4/5)*(4/5);rw [div_mul_cancel₀ _ (by norm_num : ((4/5):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL1_01.yAt t := by unfold t;norm_num [lineL1_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (19/10) with upper|lo1
  · left
    exact ⟨lineL1_01.segment (p:=(41/100)) (q:=(7/4)) (c:=1) (d:=(1/5)) (e:=(979/1000)) lo upper (by norm_num [lineL1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]), lineL1_01.segment (p:=(41/100)) (q:=(7/4)) (c:=1) (d:=(-(1/5))) (e:=(979/1000)) lo upper (by norm_num [lineL1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])⟩
  right;right;left
  exact lineL1_01.tail (p:=(41/100)) (q:=(7/4)) (c:=(-((41/100)^2+(7/4)^2+1)/2)) (d:=(41/100)) (e:=(7/4)) lo1 (by norm_num [lineL1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
#print axioms nearL1_01

def lineL1_12 : Line2 := ⟨(43/40),(-(37/40)),(43/40),(-(93/200))⟩
theorem nearL1_12 : rowL1.PairOK (77/50) (3/20) (61/100) (-2) (41/100) (7/4) (-(2/5)) (-(7/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(43/40))/(43/40)
  have lo : (-(3837/9916)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL1_12.xAt t := by unfold t;change X = (43/40) + (X-(43/40))/(43/40)*(43/40);rw [div_mul_cancel₀ _ (by norm_num : ((43/40):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL1_12.yAt t := by unfold t;norm_num [lineL1_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (7/5) with upper|lo1
  · right;left
    exact ⟨lineL1_12.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=(1/5)) (e:=(-(979/1000))) lo upper (by norm_num [lineL1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]), lineL1_12.segment (p:=(77/50)) (q:=(3/20)) (c:=1) (d:=(-(1/5))) (e:=(-(979/1000))) lo upper (by norm_num [lineL1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])⟩
  right;right;left
  exact lineL1_12.tail (p:=(77/50)) (q:=(3/20)) (c:=(-((77/50)^2+(3/20)^2+1)/2)) (d:=(77/50)) (e:=(3/20)) lo1 (by norm_num [lineL1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
#print axioms nearL1_12

def lineL1_23 : Line2 := ⟨(21/200),(-(207/200)),(-(193/200)),(-(101/200))⟩
theorem nearL1_23 : rowL1.PairOK (61/100) (-2) (-(2/5)) (-(7/100)) (41/100) (7/4) (77/50) (3/20) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(21/200))/(-(193/200))
  have lo : (-(5693/9916)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL1_23.xAt t := by unfold t;change X = (21/200) + (X-(21/200))/(-(193/200))*(-(193/200));rw [div_mul_cancel₀ _ (by norm_num : ((-(193/200)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL1_23.yAt t := by unfold t;norm_num [lineL1_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (21/10) with upper|lo1
  · right;left
    exact ⟨lineL1_23.segment (p:=(61/100)) (q:=(-2)) (c:=1) (d:=(1/5)) (e:=(-(979/1000))) lo upper (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]), lineL1_23.segment (p:=(61/100)) (q:=(-2)) (c:=1) (d:=(-(1/5))) (e:=(-(979/1000))) lo upper (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])⟩
  right;right;right;left
  have w := lineL1_23.tail (p:=(61/100)) (q:=(-2)) (c:=(-((61/100)^2+(-2)^2)/(2*rowL1.A))) (d:=((61/100)/rowL1.A-1)) (e:=((-2)/rowL1.A)) lo1 (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
  have z := lineL1_23.tail (p:=(61/100)) (q:=(-2)) (c:=(-((61/100)^2+(-2)^2)/(2*rowL1.A))) (d:=((61/100)/rowL1.A-1)) (e:=((-2)/rowL1.A-0)) lo1 (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
  exact ⟨w,z,z,w⟩
#print axioms nearL1_23

def lineL1_30 : Line2 := ⟨(1/200),(21/25),(-(91/100)),(81/200)⟩
theorem nearL1_30 : rowL1.PairOK (-(2/5)) (-(7/100)) (41/100) (7/4) (77/50) (3/20) (61/100) (-2) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(1/200))/(-(91/100))
  have lo : (-(9201/16763)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineL1_30.xAt t := by unfold t;change X = (1/200) + (X-(1/200))/(-(91/100))*(-(91/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(91/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineL1_30.yAt t := by unfold t;norm_num [lineL1_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t 2 with upper|lo1
  · left
    exact ⟨lineL1_30.segment (p:=(-(2/5))) (q:=(-(7/100))) (c:=1) (d:=(1/5)) (e:=(979/1000)) lo upper (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]), lineL1_30.segment (p:=(-(2/5))) (q:=(-(7/100))) (c:=1) (d:=(-(1/5))) (e:=(979/1000)) lo upper (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])⟩
  right;right;right;left
  have w := lineL1_30.tail (p:=(-(2/5))) (q:=(-(7/100))) (c:=(-((-(2/5))^2+(-(7/100))^2)/(2*rowL1.A))) (d:=((-(2/5))/rowL1.A-1)) (e:=((-(7/100))/rowL1.A)) lo1 (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
  have z := lineL1_30.tail (p:=(-(2/5))) (q:=(-(7/100))) (c:=(-((-(2/5))^2+(-(7/100))^2)/(2*rowL1.A))) (d:=((-(2/5))/rowL1.A-1)) (e:=((-(7/100))/rowL1.A-0)) lo1 (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1]) (by norm_num [lineL1_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowL1])
  exact ⟨w,z,z,w⟩
#print axioms nearL1_30

def lineL1_02 : Line2 := ⟨(51/100),(-(1/8)),(15/8),(1/10)⟩
theorem nearL1_02 : rowL1.PairOK (41/100) (7/4) (61/100) (-2) (77/50) (3/20) (-(2/5)) (-(7/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(51/100))/(15/8)
  have lo : (5389/6803) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(23891/39175)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearL1_02
end
end Piercing.Simplified

import NearSpec
namespace Piercing.Simplified
noncomputable section
set_option maxHeartbeats 3000000
def rowA0 : Profile := ⟨0,(1/4),(121/125),(4/3),true,false,false⟩

def lineA0_13 : Line2 := ⟨(117/200),0,(-(1/100)),(193/200)⟩
theorem nearA0_13 : rowA0.PairOK (31/20) (1/100) (-(19/50)) (-(1/100)) (7/20) (48/25) (37/100) (-(183/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(117/200))/(-(1/100))
  have lo : (-(12319/17638)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (28103/37103) := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA0_13.xAt t := by unfold t;change X = (117/200) + (X-(117/200))/(-(1/100))*(-(1/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(1/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA0_13.yAt t := by unfold t;norm_num [lineA0_13,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (-(1/5)) with upper|lo1
  · right;left
    exact ⟨lineA0_13.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=(1/4)) (e:=(-(121/125))) lo upper (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]), lineA0_13.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=(-(1/4))) (e:=(-(121/125))) lo upper (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])⟩
  rcases le_total t 0 with upper|lo2
  · right;right;right;right;left
    simpa only [zero_mul, add_zero, Line2.distAt] using lineA0_13.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=0) (e:=0) lo1 upper (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
  left
  exact ⟨lineA0_13.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=(1/4)) (e:=(121/125)) lo2 hi (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]), lineA0_13.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=0) (e:=(121/125)) lo2 hi (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_13,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])⟩
#print axioms nearA0_13

def lineA0_01 : Line2 := ⟨(19/20),(193/200),(191/200),(3/5)⟩
theorem nearA0_01 : rowA0.PairOK (7/20) (48/25) (31/20) (1/100) (37/100) (-(183/100)) (-(19/50)) (-(1/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(19/20))/(191/200)
  have lo : (-(14475/37103)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA0_01.xAt t := by unfold t;change X = (19/20) + (X-(19/20))/(191/200)*(191/200);rw [div_mul_cancel₀ _ (by norm_num : ((191/200):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA0_01.yAt t := by unfold t;norm_num [lineA0_01,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (12/5) with upper|lo1
  · left
    exact ⟨lineA0_01.segment (p:=(7/20)) (q:=(48/25)) (c:=1) (d:=(1/4)) (e:=(121/125)) lo upper (by norm_num [lineA0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]), lineA0_01.segment (p:=(7/20)) (q:=(48/25)) (c:=1) (d:=0) (e:=(121/125)) lo upper (by norm_num [lineA0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])⟩
  right;right;left
  exact lineA0_01.tail (p:=(7/20)) (q:=(48/25)) (c:=(-((7/20)^2+(48/25)^2+1)/2)) (d:=(7/20)) (e:=(48/25)) lo1 (by norm_num [lineA0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_01,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
#print axioms nearA0_01

def lineA0_12 : Line2 := ⟨(24/25),(-(91/100)),(23/25),(-(59/100))⟩
theorem nearA0_12 : rowA0.PairOK (31/20) (1/100) (37/100) (-(183/100)) (7/20) (48/25) (-(19/50)) (-(1/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(24/25))/(23/25)
  have lo : (-(14111/35276)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA0_12.xAt t := by unfold t;change X = (24/25) + (X-(24/25))/(23/25)*(23/25);rw [div_mul_cancel₀ _ (by norm_num : ((23/25):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA0_12.yAt t := by unfold t;norm_num [lineA0_12,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (17/10) with upper|lo1
  · right;left
    exact ⟨lineA0_12.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=(1/4)) (e:=(-(121/125))) lo upper (by norm_num [lineA0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]), lineA0_12.segment (p:=(31/20)) (q:=(1/100)) (c:=1) (d:=(-(1/4))) (e:=(-(121/125))) lo upper (by norm_num [lineA0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])⟩
  right;right;left
  exact lineA0_12.tail (p:=(31/20)) (q:=(1/100)) (c:=(-((31/20)^2+(1/100)^2+1)/2)) (d:=(31/20)) (e:=(1/100)) lo1 (by norm_num [lineA0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_12,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
#print axioms nearA0_12

def lineA0_23 : Line2 := ⟨(-(1/200)),(-(23/25)),(-(91/100)),(-(3/8))⟩
theorem nearA0_23 : rowA0.PairOK (37/100) (-(183/100)) (-(19/50)) (-(1/100)) (7/20) (48/25) (31/20) (1/100) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(1/200)))/(-(91/100))
  have lo : (-(11571/17638)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA0_23.xAt t := by unfold t;change X = (-(1/200)) + (X-(-(1/200)))/(-(91/100))*(-(91/100));rw [div_mul_cancel₀ _ (by norm_num : ((-(91/100)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA0_23.yAt t := by unfold t;norm_num [lineA0_23,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (9/5) with upper|lo1
  · right;left
    exact ⟨lineA0_23.segment (p:=(37/100)) (q:=(-(183/100))) (c:=1) (d:=(1/4)) (e:=(-(121/125))) lo upper (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]), lineA0_23.segment (p:=(37/100)) (q:=(-(183/100))) (c:=1) (d:=(-(1/4))) (e:=(-(121/125))) lo upper (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])⟩
  right;right;right;left
  have w := lineA0_23.tail (p:=(37/100)) (q:=(-(183/100))) (c:=(-((37/100)^2+(-(183/100))^2)/(2*rowA0.A))) (d:=((37/100)/rowA0.A-1)) (e:=((-(183/100))/rowA0.A)) lo1 (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
  have z := lineA0_23.tail (p:=(37/100)) (q:=(-(183/100))) (c:=(-((37/100)^2+(-(183/100))^2)/(2*rowA0.A))) (d:=((37/100)/rowA0.A-1)) (e:=((-(183/100))/rowA0.A-0)) lo1 (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_23,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
  exact ⟨w,z,z,w⟩
#print axioms nearA0_23

def lineA0_30 : Line2 := ⟨(-(3/200)),(191/200),(-(193/200)),(73/200)⟩
theorem nearA0_30 : rowA0.PairOK (-(19/50)) (-(1/100)) (7/20) (48/25) (31/20) (1/100) (37/100) (-(183/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(-(3/200)))/(-(193/200))
  have lo : (-(22778/37103)) ≤ t := by unfold t;linarith only [eq,l,h]
  have hx : X = lineA0_30.xAt t := by unfold t;change X = (-(3/200)) + (X-(-(3/200)))/(-(193/200))*(-(193/200));rw [div_mul_cancel₀ _ (by norm_num : ((-(193/200)):ℝ) ≠ 0),add_sub_cancel]
  have hy : Y = lineA0_30.yAt t := by unfold t;norm_num [lineA0_30,Line2.yAt];linarith only [eq]
  rw [hx,hy]
  rcases le_total t (17/10) with upper|lo1
  · left
    exact ⟨lineA0_30.segment (p:=(-(19/50))) (q:=(-(1/100))) (c:=1) (d:=(1/4)) (e:=(121/125)) lo upper (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]), lineA0_30.segment (p:=(-(19/50))) (q:=(-(1/100))) (c:=1) (d:=0) (e:=(121/125)) lo upper (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])⟩
  right;right;right;left
  have w := lineA0_30.tail (p:=(-(19/50))) (q:=(-(1/100))) (c:=(-((-(19/50))^2+(-(1/100))^2)/(2*rowA0.A))) (d:=((-(19/50))/rowA0.A-1)) (e:=((-(1/100))/rowA0.A)) lo1 (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
  have z := lineA0_30.tail (p:=(-(19/50))) (q:=(-(1/100))) (c:=(-((-(19/50))^2+(-(1/100))^2)/(2*rowA0.A))) (d:=((-(19/50))/rowA0.A-1)) (e:=((-(1/100))/rowA0.A-0)) lo1 (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0]) (by norm_num [lineA0_30,Line2.Check,Line2.xAt,Line2.yAt,Line2.Slope,Line2.RateCert,rowA0])
  exact ⟨w,z,z,w⟩
#print axioms nearA0_30

def lineA0_02 : Line2 := ⟨(9/25),(9/200),(15/8),(1/100)⟩
theorem nearA0_02 : rowA0.PairOK (7/20) (48/25) (37/100) (-(183/100)) (31/20) (1/100) (-(19/50)) (-(1/100)) := by
  intro X Y eq l h
  unfold pow2 at eq l h
  let t : ℝ := (X-(9/25))/(15/8)
  have lo : (29651/27761) ≤ t := by unfold t;linarith only [eq,l,h]
  have hi : t ≤ (-(10492/22309)) := by unfold t;linarith only [eq,l,h]
  exfalso;linarith only [lo,hi]
#print axioms nearA0_02
end
end Piercing.Simplified

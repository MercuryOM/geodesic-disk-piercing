import CircleBasic
open Real Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Inside
variable {A : Room} {C E : Target A} {σ q φ r m y t b : ℝ} {p u : Plane}

theorem cut_angle (hp : 0 < q) (hq : q ≤ 34.5) (lo : 48.5+q ≤ y) (hi : y ≤ 83) :
    ∃ b : ℝ, 0 ≤ b ∧ b < 2.5 ∧ b*si y = 4*si q := by
  have sy := si_pos (show 0 < y by linarith) (by linarith)
  have sq := si_pos hp (by linarith)
  refine ⟨4*si q/si y,by positivity,?_,div_mul_cancel₀ _ sy.ne'⟩
  rw [div_lt_iff₀ sy]
  have a := sin_inc (by linarith) (by linarith) lo
  have add : si (48.5+q) = si 48.5*co q+co 48.5*si q := by
    rw [si,show rad (48.5+q)=rad 48.5+rad q by unfold rad;ring,sin_add];rfl
  rw [add] at a
  have c : 0.824 ≤ co q := cosL345.le.trans (co_anti hp.le (by norm_num) hq)
  have d : si q ≤ 0.567 := by
    apply (sin_inc hp.le (by norm_num) hq).trans
    rw [sin_comp,show (90:ℝ)-34.5=55.5 by norm_num];exact cosU555.le
  have f : 0.748 ≤ si 48.5 := by
    rw [sin_comp,show (90:ℝ)-48.5=41.5 by norm_num];exact cosL415.le
  linarith only [a,d,mul_le_mul f c (by norm_num) (by linarith),
    mul_le_mul_of_nonneg_right cosL485.le sq.le]

theorem cut_chord (h : Against C E σ q) (hq : q ≤ 34.5)
    (hb : 0 ≤ b) (hb' : b < 2.5) (eq : b*si (φ+q)=4*si q) :
    dist ((4:ℝ) • C.u) (b • rot C.u (σ*φ)) = 4*co q-b*co (φ+q) := by
  have tr : co φ = co (φ+q)*co q+si (φ+q)*si q := by
    change cos (rad φ) = _
    rw [show rad φ=rad (φ+q)-rad q by unfold rad;ring,cos_sub];rfl
  have a : 0.824 ≤ co q := cosL345.le.trans (co_anti h.pos.le (by norm_num) hq)
  have c : co (φ+q) ≤ 1 := cos_le_one _
  apply (sq_eq_sq₀ dist_nonneg (by nlinarith)).mp
  rw [dist_eq_norm,norm_sub_sq_real,Basis.norm_axis C.hu,Basis.norm_axis (unit C.hu _),
    real_inner_smul_left,real_inner_smul_right,dot_rot C.hu,co_sign h.sign,tr]
  have b1 := trig q
  have b2 := trig (φ+q)
  linarith only [b1,congrArg (fun s => b^2*s) b2,
    congrArg (fun s => s^2) eq,congrArg (fun s => s*si q) eq]

theorem radial_visible (vis : Visible A.P A.o p) (eq : p-A.o=t • u) (ht : 0 < t)
    (hb : 0 ≤ b) (le : b ≤ t) :
    Visible A.P (A.o+b • u) p := by
  have e := (line_between A.o p (show b/t ∈ timeSet from
    ⟨div_nonneg hb ht.le,(div_le_one ht).mpr le⟩)).mem_segment
  rw [linePt,eq,smul_smul,div_mul_cancel₀ _ ht.ne'] at e
  exact visible_iff.mpr (((convex_segment A.o p).segment_subset e
    (right_mem_segment ℝ A.o p)).trans (visible_iff.mp vis))

theorem chord_step (vis : Visible A.P A.o p) (eq : p-A.o=t • u) (ht : 0 < t)
    (hb : 0 ≤ b) (lo : b < r) (hi : r < t) (c : Target A) (a : ℝ)
    (l : d A.P c.c (A.o+b • u)-c.r+b*a < r*a)
    (h : d A.P c.c p-c.r+t*a < r*a) :
    d A.P c.c (A.o+r • u)-c.r < 0 := by
  let w := (r-b)/(t-b)
  have pos := sub_pos.mpr (lo.trans hi)
  have wp : 0 < w := div_pos (sub_pos.mpr lo) pos
  have wt : w < 1 := (div_lt_one pos).mpr (by linarith)
  have e : w*(t-b)=r-b := div_mul_cancel₀ _ pos.ne'
  have v := radial_visible vis eq ht hb (lo.trans hi).le
  have g := visible_convex A.hp c.mem (by simpa using v start_mem) (by simpa using v end_mem)
    v (show w ∈ timeSet from ⟨wp.le,wt.le⟩)
  rw [linePt,← sub_sub,eq,← sub_smul,smul_smul,e,add_assoc,← add_smul,
    show b+(r-b)=r by ring] at g
  linarith only [g,mul_lt_mul_of_pos_left l (sub_pos.mpr wt),mul_lt_mul_of_pos_left h wp,
    congrArg (fun z => z*a) e]

theorem cross_test (h : Against C E σ q) (g : Level r m) (hq : q ≤ 34.5)
    (lo : 48.5 ≤ φ) (hi : φ+q ≤ 83) (deep : 4*A.ρ ≤ d A.P A.o C.c)
    (near : r*(co φ-co (φ+q)) < C.z*(1+co (φ+q))+E.z*(1+co φ))
    (far : 1 < r*co (φ+q)+4*(1-co q)) : err C r (σ*φ) < 0 := by
  let e := rot C.u (σ*φ)
  have he := unit C.hu (σ*φ)
  have qp := h.pos
  have small : q < 180 := by linarith
  obtain ⟨w,hw,t,ht,vis,eq,j,k⟩ :=
    h.meet.cross (h.indep small) he (h.fan (by linarith) (by linarith) small)
  rw [inner_add_left,h.opp_dot,dot_rot C.hu,co_sign h.sign] at j
  rw [h.opp_dot] at k
  have pos := A.pos
  have rp : 0 < r := by linarith [g.lo]
  have coY : 0 < co (φ+q) := by
    linarith only [cosL83,co_anti (by linarith : 0 ≤ φ+q) (by norm_num) hi]
  unfold err spot
  rw [loc_smul]
  rcases le_or_gt t (r*A.ρ) with small'|big
  · have tri := nearMix (t/A.ρ) r (co φ) (co (φ+q)) C.z E.z (div_pos ht pos) rp
      C.hz E.hz coY.le (by rw [div_mul_eq_mul_div,le_div_iff₀ pos];linarith only [j]) near
    have size := mul_lt_mul_of_pos_right tri pos
    rw [add_mul,mul_right_comm (t/A.ρ),div_mul_cancel₀ _ pos.ne'] at size
    have pv := Simplified.chord A.ball
      (show dist A.o w ≤ 4*A.ρ by
        rw [dist_comm,dist_eq_norm,eq,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos ht]
        exact small'.trans (mul_le_mul_of_nonneg_right (by linarith [g.hi]) pos.le))
      (show dist A.o (A.o+(r*A.ρ) • e) ≤ 4*A.ρ by
        rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,
          abs_of_pos (mul_pos rp pos)]
        exact mul_le_mul_of_nonneg_right (by linarith [g.hi]) pos.le)
    have tr := d_triangle A.hp C.mem hw (show A.o+(r*A.ρ) • e ∈ A.P by simpa using pv end_mem)
    rw [pv.eq_dist] at tr
    have ed : dist w (A.o+(r*A.ρ) • e) = r*A.ρ-t := by
      rw [dist_comm,dist_eq_norm,show A.o+(r*A.ρ) • e-w = (r*A.ρ-t) • e by
        rw [sub_smul,← show w-A.o=t • e from eq];module,norm_smul,he,mul_one,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr small')]
    change d A.P C.c (A.o+(r*A.ρ) • e)-C.r < 0
    linarith only [tr,k,ed,size]
  obtain ⟨b,hb,bl,id⟩ := cut_angle qp hq (by linarith) hi
  apply chord_step vis eq ht (mul_nonneg hb pos.le)
    (mul_lt_mul_of_pos_right (bl.trans_le g.lo) pos) big C (co (φ+q))
  · have v := via C he (by norm_num) le_rfl deep hb (by linarith)
    rw [spot,loc_smul,cut_chord h hq hb bl id] at v
    linarith only [v,mul_lt_mul_of_pos_right (C.le.trans_lt far) pos]
  linarith only [k,mul_pos E.hz pos,mul_pos (mul_pos rp pos) coY]
#print axioms cross_test
end Piercing.Inside

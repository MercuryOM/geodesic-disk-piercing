import ArcWidth
open Real Set Filter
open scoped Topology
noncomputable section
namespace Piercing.Inside
variable {A : Room} {r m l b : ℝ}

def radAt (m : ℝ) := 5*co m
def Ready (C : Target A) (m : ℝ) := ∃ l b, Arc C (radAt m) l b ∧ 2*m ≤ l+b

theorem ready_closed (C : Target A) {a : ℝ} : IsCompact {m ∈ Icc a 60 | Ready C m} := by
  let K : Set (ℝ × ℝ × ℝ) := Icc a 60 ×ˢ (Icc 0 90 ×ˢ Icc 0 90)
  let S := K ∩ {z | 2*z.1 ≤ z.2.1+z.2.2} ∩
    ⋂ t : ℝ, {z | Hit C (radAt z.1) (max (-z.2.1) (min z.2.2 t))}
  have cp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have g : IsCompact S := by
    apply IsCompact.inter_right
    · exact cp.inter_right (isClosed_le (by fun_prop) (by fun_prop))
    apply isClosed_iInter
    intro t
    apply (compact_disk A.hp.1 C.c C.hr).isClosed.preimage
      (show Continuous (fun z : ℝ × ℝ × ℝ =>
        place A (radAt z.1) C.u (max (-z.2.1) (min z.2.2 t))) by
        unfold place spot loc radAt rot co si rad;fun_prop)
  have eq : {m ∈ Icc a 60 | Ready C m} = Prod.fst '' S := by
    ext t
    constructor
    · rintro ⟨ht,l,b,h,le⟩
      refine ⟨(t,l,b),⟨⟨⟨ht,⟨h.left,h.top⟩,h.right,h.high⟩,le⟩,?_⟩,rfl⟩
      apply mem_iInter.mpr
      intro x
      exact h.hit _ (le_max_left _ _) (max_le (by linarith [h.left,h.right]) (min_le_left _ _))
    rintro ⟨⟨m,l,b⟩,⟨⟨⟨ht,hl,hb⟩,le⟩,all⟩,rfl⟩
    refine ⟨ht,l,b,⟨hl.1,hb.1,hl.2,hb.2,?_⟩,le⟩
    intro x hx hxb
    have h : Hit C (radAt m) (max (-l) (min b x)) := mem_iInter.mp all x
    rwa [min_eq_right hxb,max_eq_right hx] at h
  rw [eq];exact g.image continuous_fst

theorem start_level : ∃ a, Level 2.8 a := by
  have c : ContinuousOn (fun x => -radAt x) (Icc (55.9:ℝ) 60) := by
    unfold radAt co rad;fun_prop
  have q : (-2.8:ℝ) ∈ Icc (-radAt 55.9) (-radAt 60) := by
    unfold radAt;constructor <;> linarith [cosL559,co60]
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc (by norm_num) c q
  change -radAt a = -2.8 at e
  exact ⟨a,by norm_num,by norm_num,ha.1,ha.2,by unfold radAt at e;linarith⟩

theorem next_level {a : ℝ} (g : Level 2.8 a) (h : m ∈ Icc a 60) : Level (radAt m) m := by
  have lo := g.left.trans h.1
  have hi := h.2
  refine ⟨?_,?_,lo,hi,rfl⟩
  · unfold radAt
    linarith only [co_anti (by linarith : 0 ≤ m) (by norm_num) hi,co60]
  unfold radAt
  linarith only [co_anti (by linarith [g.left] : 0 ≤ a) (by linarith) h.1,g.eq]

theorem persist (C : Target A) (g : Level (radAt m) m) (high : 2*m < total C (radAt m)) :
    ∀ᶠ y in 𝓝 m, Ready C y := by
  let d := (total C (radAt m)-2*m)/4
  let a := width C (radAt m) (-1)
  let b := width C (radAt m) 1
  have ap : 48.5 ≤ a := common_width C g (.inr rfl)
  have bp : 48.5 ≤ b := common_width C g (.inl rfl)
  have ah : a ≤ 90 := width_hi _ _ _
  have bh : b ≤ 90 := width_hi _ _ _
  have dp : 0 < d := by unfold d;linarith
  have dh : d < 48.5 := by
    change (a+b-2*m)/4 < _
    linarith only [ah,bh,g.left]
  have le : 2*m < a-d+(b-d) := by
    change 2*m < a+b at high
    change 2*m < a-( (a+b-2*m)/4 )+(b-( (a+b-2*m)/4 ))
    linarith only [high]
  have ev : ∀ᶠ y in 𝓝 m, ∀ x ∈ Icc (-(a-d)) (b-d), err C (radAt y) x < 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have strict : err C (radAt m) x < 0 := by
      rcases le_total x 0 with l|l
      · simpa using before_stop (neg_nonneg.mpr l) (show -x < a by linarith [hx.1])
      simpa using before_stop l (show x < b by linarith [hx.2])
    let f := fun z : ℝ × ℝ => place A (radAt z.1) C.u z.2
    have cf : Continuous f := by unfold f place spot loc rot radAt co si rad;fun_prop
    have mem : f (m,x) ∈ interior A.P := by
      apply A.inside
      rw [norm_smul,unit C.hu,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith [g.lo] : 0 < radAt m)]
      linarith [g.hi]
    have coe := (continuous_distance A.hp C.mem).continuousAt (mem_interior_iff_mem_nhds.mp mem)
    have cont : ContinuousAt (fun z : ℝ × ℝ => err C (radAt z.1) z.2) (m,x) :=
      (coe.comp cf.continuousAt).sub continuousAt_const
    exact cont.eventually (gt_mem_nhds strict)
  have near : ∀ᶠ y in 𝓝 m, 0 < radAt y ∧ radAt y < 4 := by
    have cr : Continuous radAt := by unfold radAt co rad;fun_prop
    exact cr.continuousAt.eventually (Ioo_mem_nhds (by linarith [g.lo] : 0 < radAt m) (by linarith [g.hi] : radAt m < 4))
  filter_upwards [ev,near,(show Continuous (fun y : ℝ => 2*y) by fun_prop).continuousAt.eventually
    (gt_mem_nhds le)] with y h hn l
  refine ⟨a-d,b-d,⟨by linarith,by linarith,by linarith,by linarith,?_⟩,l.le⟩
  intro x hx hx'
  refine (disk_iff A.hp C.mem C.hr).mpr ⟨?_,(sub_neg.mp (h x ⟨hx,hx'⟩)).le⟩
  apply A.mem
  rw [norm_smul,unit C.hu,mul_one,Real.norm_eq_abs,abs_of_pos hn.1];exact hn.2.le

theorem critical {ι : Type} [Finite ι] [Nonempty ι] (T : ι → Target A)
    {a : ℝ} (h : Level 2.8 a) (init : ∀ i, Ready (T i) a) :
    ∃ m, Level (radAt m) m ∧ (∀ i, Ready (T i) m) ∧
      (m = 60 ∨ ∃ i, 5/16 < (T i).z ∧ total (T i) (radAt m) ≤ 2*m) := by
  let S := ⋂ i, {m ∈ Icc a 60 | Ready (T i) m}
  have cp : IsCompact S := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact (ready_closed (T i)).of_isClosed_subset
      (isClosed_iInter fun j => (ready_closed (T j)).isClosed) (iInter_subset _ i)
  have start : a ∈ S := mem_iInter.mpr fun i => ⟨⟨le_rfl,h.right⟩,init i⟩
  obtain ⟨m,mem,top⟩ := cp.exists_isGreatest ⟨a,start⟩
  have all (i : ι) : m ∈ Icc a 60 ∧ Ready (T i) m := mem_iInter.mp mem i
  have mid := (all (Classical.arbitrary ι)).1
  have g := next_level h mid
  refine ⟨m,g,fun i => (all i).2,?_⟩
  rcases mid.2.eq_or_lt with eq|lt
  · exact .inl eq
  right
  by_contra! hn
  have ev : ∀ᶠ y in 𝓝[>] m, ∀ i, Ready (T i) y := by
    rw [eventually_all]
    intro i
    rcases le_or_gt (T i).z (5/16) with light|heavy
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)] with y hy hy'
      have level := next_level h (show y ∈ Icc a 60 from
        ⟨mid.1.trans (le_of_lt hy),le_of_lt hy'⟩)
      exact ⟨_,_,natural_arc (T i) level,by
        linarith only [light_width level (show SignOK 1 from Or.inl rfl) light,
          light_width level (show SignOK (-1) from Or.inr rfl) light]⟩
    exact (persist (T i) g (hn i heavy)).filter_mono nhdsWithin_le_nhds
  have near : ∀ᶠ y in 𝓝[>] m, m < y ∧ y ∈ S := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt),ev] with y hy hy' e
    exact ⟨hy,mem_iInter.mpr (fun j => ⟨⟨mid.1.trans (le_of_lt hy),le_of_lt hy'⟩,e j⟩)⟩
  obtain ⟨y,l,m⟩ := near.exists
  exact l.not_ge (top m)

#print axioms critical
#print axioms ready_closed
#print axioms persist
end Piercing.Inside

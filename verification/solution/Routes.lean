import MidAngle
import Margins
import Virtual
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w y : Plane} {ρ B : ℝ} {F : Plane → Plane} {i : ι}

def rate (P : Set Plane) (o x : Plane) (r ρ : ℝ) := (r-ρ)/d P o x
def target (P : Set Plane) (c : ι → Plane) (r : ι → ℝ) (o : Plane)
    (F : Plane → Plane) (u v : Plane) (i : ι) :=
  r i < d P o (c i) ∧ ∃ y : Plane, ‖y‖ = 1 ∧ F (c i) = d P o (c i) • y ∧ InFan u v (-y)

theorem target_rate (s : Supported P c r o ρ B F u v w) (hi : target P c r o F u v i) :
    gapK u v ≤ rate P o (c i) (r i) ρ := by
  obtain ⟨a,y,b,e,f⟩ := hi
  have m := s.minimum
  have hd := (m.positive.trans_le (m.radii i)).trans a
  have bound (x : Plane) (hx : x ∈ activeSet P c r o ρ F) :
      -⟪y,x⟫ ≤ rate P o (c i) (r i) ρ := by
    obtain ⟨j,hj⟩ := hx
    have lo := m.support_bound s.radial hj.2.1 hj.2.2 hj.1 i
    rw [e,real_inner_smul_right,real_inner_comm] at lo
    rw [rate,le_div_iff₀ hd]
    linarith only [lo]
  have D := m.directions s.radial
  exact (Mid.gap_projection (D.units _ s.first) (D.units _ s.second) b rfl f).elim
    (fun h => h.trans (bound u s.first)) (fun h => h.trans (bound v s.second))

def GlobMin (P : Set Plane) (c : ι → Plane) (r : ι → ℝ) (o : Plane) (ρ h : ℝ) :=
  (∃ i, r i < d P o (c i) ∧ rate P o (c i) (r i) ρ = h) ∧
  ∀ i, r i < d P o (c i) → h ≤ rate P o (c i) (r i) ρ

def GapMin (P : Set Plane) (c : ι → Plane) (r : ι → ℝ) (o : Plane) (ρ : ℝ)
    (F : Plane → Plane) (u v : Plane) (h : ℝ) :=
  (∃ i, target P c r o F u v i ∧ rate P o (c i) (r i) ρ = h) ∧
  ∀ i, target P c r o F u v i → h ≤ rate P o (c i) (r i) ρ

def LocalSize (P : Set Plane) (c : ι → Plane) (r : ι → ℝ) (o : Plane) (ρ B : ℝ)
    (F : Plane → Plane) (u v : Plane) :=
  ∀ i, target P c r o F u v i →
    (gapK u v < 0.13 → max ρ (0.44*B) ≤ r i) ∧
    (0.13 ≤ gapK u v → 100/87*ρ ≤ r i ∧ (3.2*ρ ≤ B → 4/3*ρ ≤ r i))

def Deep (P : Set Plane) (c : ι → Plane) (r : ι → ℝ) (o : Plane) (ρ : ℝ) :=
  ∀ i, r i < d P o (c i) →
    CircleInput (d P o (c i)/ρ) ((d P o (c i)-r i)/ρ)

theorem ratio_deep (m : Minimum P c r o ρ)
    (h : ∀ i, r i < d P o (c i) → 3/5 ≤ rate P o (c i) (r i) ρ) : Deep P c r o ρ := by
  intro i hi
  have hd := (m.positive.trans_le (m.radii i)).trans hi
  apply circle_of_ratio (r := r i/ρ) (div_pos hd m.positive) (sub_div _ _ _)
    (div_pos (sub_pos.mpr hi) m.positive)
  · rw [div_le_one m.positive,d_symm]
    exact m.bound i
  have he : (r i/ρ-1)/(d P o (c i)/ρ) = rate P o (c i) (r i) ρ := by
    unfold rate
    field_simp [hd.ne',m.positive.ne']
  rw [he]
  exact h i hi

theorem take_min [Finite ι] (A : ι → Prop) (f : ι → ℝ) (ne : ∃ i, A i) :
    ∃ h, (∃ i, A i ∧ f i = h) ∧ ∀ i, A i → h ≤ f i := by
  obtain ⟨j,hj,e⟩ := (Set.toFinite {i | A i}).exists_minimalFor f _ ne
  exact ⟨f j,⟨j,hj,rfl⟩,fun i hi => le_of_not_gt fun h => h.not_ge (e hi h.le)⟩

theorem route [Finite ι] (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) :
    0 < gapK u v ∧ gapK u v < 1/3 ∧
    ((∃ h, GlobMin P c r o ρ h ∧ 0 ≤ h ∧
          ((4*ρ ≤ B ∧ h ≤ 0.60) ∨ (3.2*ρ ≤ B ∧ B < 4*ρ ∧ h ≤ 1/4))) ∨
      (4*ρ ≤ B ∧ Deep P c r o ρ) ∨
      (B < 4*ρ ∧ 1/4 < gapK u v ∧ ρ/gapK u v ≤ B) ∨
      (B < 4*ρ ∧ B < ρ/gapK u v ∧ LocalSize P c r o ρ B F u v) ∨
      (B < 4*ρ ∧ B < ρ/gapK u v ∧ gapK u v < 0.13 ∧
        ∃ h, GapMin P c r o ρ F u v h ∧ gapK u v ≤ h ∧ h < 19/44 ∧
          25*ρ/(11*(1-h)) < B)) := by
  have m := s.minimum
  have pos := m.positive
  have kb : 0 < gapK u v := half_pos (norm_pos_iff.mpr
    ((m.directions s.radial).nonopp _ s.first _ s.second))
  have kt : gapK u v < 1/3 := lt_of_not_ge fun hk =>
    fail (m.midpoint s.radial s.first s.second s.surrounds.1 hk)
  refine ⟨kb,kt,?_⟩
  have exists_t : ∃ i, target P c r o F u v i := by
    by_contra h
    exact fail ⟨o,m.origin,fun j y hj hy ey fy => (h ⟨j,sub_pos.mp hj,y,hy,ey,fy⟩).elim⟩
  obtain ⟨i,hi⟩ := exists_t
  obtain ⟨h,hm⟩ : ∃ h, GlobMin P c r o ρ h := take_min _ _ ⟨i,hi.1⟩
  have positive (j : ι) (hj : r j < d P o (c j)) := (pos.trans_le (m.radii j)).trans hj
  have hn : 0 ≤ h := by
    obtain ⟨j,hj,eq⟩ := hm.1
    rw [← eq]
    exact div_nonneg (sub_nonneg.mpr (m.radii j)) (positive j hj).le
  rcases le_or_gt (4*ρ) B with hb|hb
  · rcases le_or_gt h 0.60 with l|l
    · exact Or.inl ⟨h,hm,hn,Or.inl ⟨hb,l⟩⟩
    exact Or.inr (Or.inl ⟨hb,ratio_deep m (fun j hj => by linarith [hm.2 j hj])⟩)
  by_cases small : 3.2*ρ ≤ B ∧ h ≤ 1/4
  · exact Or.inl ⟨h,hm,hn,Or.inr ⟨small.1,hb,small.2⟩⟩
  right;right
  rcases le_or_gt (ρ/gapK u v) B with hF|hF
  · left
    refine ⟨hb,?_,hF⟩
    have le := (div_le_iff₀ kb).mp hF
    apply lt_of_mul_lt_mul_left _ pos.le
    linarith only [le,mul_lt_mul_of_pos_right hb kb]
  right
  obtain ⟨l,lm⟩ : ∃ l, GapMin P c r o ρ F u v l := take_min _ _ ⟨i,hi⟩
  have kl : gapK u v ≤ l := by
    obtain ⟨j,hj,e⟩ := lm.1
    rw [← e];exact target_rate s hj
  have lp := kb.trans_le kl
  by_cases ext : gapK u v < 0.13 ∧ 25*ρ < B*(11*(1-l))
  · right
    have lt : l < 19/44 := by
      have bpos := pos.trans s.clearance.strict
      apply lt_of_mul_lt_mul_left _ bpos.le
      linarith only [ext.2,hb]
    exact ⟨hb,hF,ext.1,l,lm,kl,lt,(div_lt_iff₀ (by linarith)).mpr ext.2⟩
  left
  refine ⟨hb,hF,?_⟩
  intro j hj
  have hd := positive j hj.1
  have hh := (le_div_iff₀ hd).mp (lm.2 j hj)
  constructor
  · intro k
    have a : B*(11*(1-l)) ≤ 25*ρ := le_of_not_gt (fun h' => ext ⟨k,h'⟩)
    have b : ρ ≤ r j*(1-l) := by linarith only [hh,mul_le_mul_of_nonneg_left hj.1.le lp.le]
    have hl : 0 < 1-l := pos_of_mul_pos_right (pos.trans_le b) (pos.le.trans (m.radii j))
    exact max_le (m.radii j) (le_of_mul_le_mul_right (by linarith only [a,b]) hl)
  intro k
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_right (k.trans kl) hd.le,hj.1]
  intro hB
  have hq : 1/4 < h := lt_of_not_ge fun h' => small ⟨hB,h'⟩
  have h1 := (le_div_iff₀ hd).mp (hq.le.trans (hm.2 j hj.1))
  linarith only [h1,hj.1]

#print axioms target_rate
#print axioms ratio_deep
#print axioms route
end Piercing.Simplified

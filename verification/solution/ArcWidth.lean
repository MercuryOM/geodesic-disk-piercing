import ArcRows
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside
variable {A : Room} {C E : Target A} {σ q x r m y l b : ℝ}

def place (A : Room) (r : ℝ) (u : Plane) (x : ℝ) := spot A r (rot u x)
def Hit (C : Target A) (r x : ℝ) := place A r C.u x ∈ geoDisk A.P C.c C.r
def stopSet (C : Target A) (r σ : ℝ) :=
  {x | 0 ≤ x ∧ (90 ≤ x ∨ 0 ≤ err C r (σ*x))}
def width (C : Target A) (r σ : ℝ) := sInf (stopSet C r σ)
def total (C : Target A) (r : ℝ) := width C r (-1) + width C r 1

theorem stop_ne (C : Target A) (r σ : ℝ) : (stopSet C r σ).Nonempty :=
  ⟨90,by norm_num,Or.inl le_rfl⟩

theorem width_lo (C : Target A) (r σ : ℝ) : 0 ≤ width C r σ :=
  le_csInf (stop_ne _ _ _) fun _ h => h.1
theorem width_hi (C : Target A) (r σ : ℝ) : width C r σ ≤ 90 :=
  csInf_le ⟨0,fun _ h => h.1⟩ (show (90:ℝ) ∈ stopSet C r σ from ⟨by norm_num,.inl le_rfl⟩)

theorem before_stop (hx : 0 ≤ x) (h : x < width C r σ) : err C r (σ*x) < 0 := by
  by_contra! hn
  exact h.not_ge (csInf_le ⟨0,fun _ h => h.1⟩ (show x ∈ stopSet C r σ from ⟨hx,.inr hn⟩))

theorem grow (C : Target A) (hb : b ≤ 90)
    (h : ∀ x : ℝ, 0 ≤ x → x < b → err C r (σ*x) < 0) : b ≤ width C r σ := by
  apply le_csInf (stop_ne _ _ _)
  rintro x ⟨hx,g|g⟩
  · exact hb.trans g
  exact le_of_not_gt fun lt => g.not_gt (h x hx lt)

theorem sign_abs (h : SignOK σ) (hx : 0 ≤ x) : |σ*x|=x := by
  rcases h with a|a <;> simp [a,abs_of_nonneg hx]

theorem common_width (C : Target A) (g : Level r m) (h : SignOK σ) :
    48.5 ≤ width C r σ := by
  apply grow C (by norm_num)
  intro x hx lt
  exact basic C g (.inl ((sign_abs h hx).trans_le lt.le))

theorem light_width (g : Level r m) (h : SignOK σ) (light : C.z ≤ 5/16) :
    m ≤ width C r σ := by
  apply grow C (by linarith [g.right])
  intro x hx lt
  exact basic C g (.inr (.inl ⟨light,(sign_abs h hx).trans_lt lt⟩))

theorem strict_hit (g : Level r m) (lt : err C r x < 0) : Hit C r x :=
  (disk_iff A.hp C.mem C.hr).mpr ⟨spot_mem g (unit C.hu x),(sub_neg.mp lt).le⟩

theorem closed_hit (C : Target A) (r σ : ℝ) : IsClosed {x | Hit C r (σ*x)} := by
  apply (compact_disk A.hp.1 C.c C.hr).isClosed.preimage
    (show Continuous (fun x : ℝ => place A r C.u (σ*x)) by
      unfold place spot loc rot co si rad;fun_prop)

theorem side_hit (g : Level r m) (h : SignOK σ) (hx : 0 ≤ x) (le : x ≤ width C r σ) :
    Hit C r (σ*x) := by
  have pos : 0 < width C r σ := by linarith only [common_width C g h]
  have part : Ico (0:ℝ) (width C r σ) ⊆ {x | Hit C r (σ*x)} :=
    fun _ t => strict_hit g (before_stop t.1 t.2)
  have all := closure_minimal part (closed_hit _ _ _)
  rw [closure_Ico pos.ne] at all
  exact all ⟨hx,le⟩

structure Arc (C : Target A) (r l b : ℝ) : Prop where
  left : 0 ≤ l
  right : 0 ≤ b
  top : l ≤ 90
  high : b ≤ 90
  hit : ∀ x, -l ≤ x → x ≤ b → Hit C r x

theorem natural_arc (C : Target A) (g : Level r m) :
    Arc C r (width C r (-1)) (width C r 1) := by
  refine ⟨width_lo _ _ _,width_lo _ _ _,width_hi _ _ _,width_hi _ _ _,?_⟩
  intro x a b
  rcases le_total x 0 with h|h
  · simpa using side_hit g (show SignOK (-1) from .inr rfl)
      (neg_nonneg.mpr h) (by linarith : -x ≤ width C r (-1))
  simpa using side_hit g (show SignOK 1 from .inl rfl) h b

theorem Against.flip (h : Against C E σ q) : Against E C (-σ) q := by
  refine ⟨?_,?_,h.pos,h.le,?_⟩
  · unfold Meets;rw [d_symm,add_comm];exact h.meet
  · rcases h.sign with e|e <;> simp [SignOK,e]
  rw [h.eq,rot_add,neg_mul,add_neg_cancel,rot_zero]

theorem outer_first (g : Level 2.8 m) (h : Against C E σ q) (heavy : 5/16 < C.z) :
    180 ≤ q+width E 2.8 (-σ)+2*width C 2.8 σ := by
  rcases le_or_gt E.z (5/16) with z|z
  · have l := light_width g h.flip.sign z
    have w : 62.05-q/2 ≤ width C 2.8 σ := grow C (by linarith [h.pos])
      (fun _ a b => row_hit g h heavy a (.inr (.inl ⟨rfl,b⟩)))
    linarith only [l,w,g.left]
  have a : 60-q/3 ≤ width C 2.8 σ := grow C (by linarith [h.pos])
    (fun _ a b => row_hit g h heavy a (.inl ⟨rfl,z,b⟩))
  have b : 60-q/3 ≤ width E 2.8 (-σ) := grow E (by linarith [h.pos])
    (fun _ a b => row_hit g h.flip z a (.inl ⟨rfl,heavy,b⟩))
  linarith

theorem outer_varied (g : Level r m) (h : Against C E σ q) (heavy : 5/16 < C.z) :
    180 ≤ q+width E r (-σ)+(m+width C r σ) := by
  rcases le_or_gt E.z (5/16) with z|z
  · have l := light_width g h.flip.sign z
    have w : 60+2*(60-m)-q ≤ width C r σ := grow C (by linarith [h.pos,g.left])
      (fun _ a b => row_hit g h heavy a (.inr (.inr (.inr b))))
    linarith only [l,w]
  have a : 60+(60-m)/2-q/2 ≤ width C r σ := grow C (by linarith [h.pos,g.left])
    (fun _ a b => row_hit g h heavy a (.inr (.inr (.inl ⟨z,b⟩))))
  have b : 60+(60-m)/2-q/2 ≤ width E r (-σ) := grow E (by linarith [h.pos,g.left])
    (fun _ a b => row_hit g h.flip z a (.inr (.inr (.inl ⟨heavy,b⟩))))
  linarith

#print axioms natural_arc
#print axioms outer_first
#print axioms outer_varied
end Piercing.Inside

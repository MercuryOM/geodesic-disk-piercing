import StripUse
import StripEdge
open Set
open scoped RealInnerProductSpace
namespace Piercing
open Strip (Point Fits Catalog Upright un)
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B h r c s : ℝ} {F : Plane → Plane} {u v w a x e : Plane} {i j : ι}

def Position (r c s h : ℝ) : Prop :=
  (r*(1-c) < 1.8 ∧ ∃ t, Catalog t ∧ Fits t r c h ∧ t.ok = true ∧
    Point r c s (un t.x) (un t.y)) ∨
  (1.8 ≤ r*(1-c) ∧ ∃ y, Upright r c s y)

structure Last (P : Set Plane) {ι : Type} (C : ι → Plane) (R : ι → ℝ)
    (o : Plane) (ρ B : ℝ) (F : Plane → Plane) (u v w : Plane) (j : ι) (x : Plane)
    (i : ι) (a : Plane) (h : ℝ) (e : Plane) (r c s : ℝ) : Prop
    extends Tail P C R o ρ B F u v w j x i a h e where
  scale : r*ρ = B
  lo : 1.4 < r
  hi : r < 4
  cosine : c = max (-⟪u,e⟫) (-⟪v,e⟫)
  cpos : 0 < c
  spos : 0 ≤ s
  circle : c^2+s^2 = 1
  bound : 4 < r*(1+3*c)
  ratios_local : Low.Stairs 1 r h
  position : Position r c s h
  limiting : o+B • e ∈ closure {p : Plane | CutRay P o (unitDir o p) (dist o p) ∧
    B < dist o p ∧ dist o p < 4*ρ ∧ 0 < det2 (unitDir o p) u ∧ 0 < det2 v (unitDir o p)}

theorem Tail.limit (t : Tail P C R o ρ B F u v w j x i a h e) :
    o+B • e ∈ closure {p : Plane | CutRay P o (unitDir o p) (dist o p) ∧
      B < dist o p ∧ dist o p < 4*ρ ∧ 0 < det2 (unitDir o p) u ∧ 0 < det2 v (unitDir o p)} := by
  have S := t.hard.supported
  have hp := S.minimum.positive
  have hB := hp.trans S.clearance.strict
  let L := if B < 3*ρ then 3.2*ρ else 4*ρ
  have hL : B < L := by unfold L;split <;> linarith [t.hard.close]
  let A := {z : Plane | dist o z < L ∧ ρ*dist o z < B^2}
  have op : IsOpen A := by
    unfold A
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
  have pa : o+B • e ∈ A := by
    change dist o (o+B • e) < L ∧ ρ*dist o (o+B • e) < B^2
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hB.le,t.unit,mul_one]
    exact ⟨hL,by linarith only [mul_lt_mul_of_pos_right S.clearance.strict hB]⟩
  have h' : o+B • e ∈ frontier Pᶜ := by rw [frontier_compl];exact t.nearest
  apply mem_closure_iff.mpr
  intro U hU pU
  obtain ⟨z,⟨m,az,bz⟩,hz⟩ := mem_closure_iff.mp h'.1 _ (hU.inter op) ⟨pU,pa⟩
  change dist o z < L at az
  have h0 : B < dist o z := lt_of_not_ge (fun le => hz (S.clearance.inner
    (by rwa [Metric.mem_closedBall,dist_comm])))
  have ne : z ≠ o := fun eq => hz (eq.symm ▸ S.minimum.origin)
  have out : o+dist o z • unitDir o z ∉ P := by rw [dir_mul ne,add_sub_cancel];exact hz
  have hi : dist o z < 4*ρ := az.trans_le (by unfold L;split <;> linarith)
  obtain ⟨p,q,_⟩ := Long.exterior t.hard t.long out (norm_unit ne) h0 hi bz
    (by intro h;simpa only [L,ite_eq_left h] using az)
  exact ⟨z,m,cut_exterior hz S.minimum.origin,h0,hi,p,q⟩

theorem Tail.last (t : Tail P C R o ρ B F u v w j x i a h e)
    (bad : ¬ Pierces (fun l => geoDisk P (C l) (R l)) P 4) :
    ∃ r c s, Last P C R o ρ B F u v w j x i a h e r c s := by
  have g := t.hard.supported
  have hp := g.minimum.positive
  let r := B/ρ
  let c := max (-⟪u,e⟫) (-⟪v,e⟫)
  let s := Real.sqrt (1-c^2)
  have eq : r*ρ = B := div_mul_cancel₀ _ hp.ne'
  have rl : 1.4 < r := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [eq]
    exact lt_trans (mul_lt_mul_of_pos_right
      (show (1.4:ℝ) < Real.sqrt 2 by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]) hp) t.deep
  have rh : r < 4 := (div_lt_iff₀ hp).mpr t.hard.close
  have rp : 0 < r := by linarith
  have b : 4 < r*(1+3*c) := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_right_comm r,eq];exact t.angular
  have cp : 0 < c := pos_of_mul_pos_right (by linarith only [b,rh] : 0 < r*c) rp.le
  have H := g.minimum.directions g.radial
  have aux {z : Plane} (hz : ‖z‖ = 1) : -⟪z,e⟫ ≤ 1 := by
    simpa only [inner_neg_left,norm_neg,hz,t.unit,mul_one] using real_inner_le_norm (-z) e
  have ch : c ≤ 1 := max_le (aux (H.units _ g.first)) (aux (H.units _ g.second))
  have sp : 0 ≤ s := Real.sqrt_nonneg _
  have unit : c^2+s^2 = 1 := by
    unfold s;rw [Real.sq_sqrt (by nlinarith only [cp,ch])];ring
  have st : Low.Stairs 1 r h := by
    have p := Low.stairs t bad
    unfold Low.Stairs at p ⊢
    simp only [mul_one,show ∀ b : ℝ, b ≤ r ↔ b*ρ ≤ B from fun _ => le_div_iff₀ hp]
    exact p
  refine ⟨r,c,s,t,eq,rl,rh,rfl,cp,sp,unit,b,st,?_,t.limit⟩
  rcases lt_or_ge (r*(1-c)) 1.8 with k|k
  · obtain ⟨z,hz,f,ok⟩ := Strip.select st ((abs_nonneg _).trans t.localRef.first) cp.le ch rl.le rh.le
    exact .inl ⟨k,z,hz,f,ok,Strip.use_point f ok rp cp.le sp unit b k⟩
  exact .inr ⟨k,Strip.upright rp rh.le cp.le sp unit b k⟩

def LastOpen : Prop :=
  ∀ {ι : Type} [Finite ι] {P : Set Plane} {C : ι → Plane} {R : ι → ℝ}
    {o : Plane} {ρ B : ℝ} {F : Plane → Plane} {u v w : Plane} {j : ι} {x : Plane}
    {i : ι} {a : Plane} {h : ℝ} {e : Plane} {r c s : ℝ},
    Last P C R o ρ B F u v w j x i a h e r c s → Pierces (fun i => geoDisk P (C i) (R i)) P 4

theorem exact_iff_last : ExactFour ↔ LastOpen := by
  rw [exact_iff_tail]
  constructor
  · intro p ι _ P C R o ρ B F u v w j x i a h e r c s t
    exact p t.toTail
  intro p ι _ P C R o ρ B F u v w j x i a h e t
  by_contra bad
  obtain ⟨r,c,s,g⟩ := t.last bad
  exact bad (p g)

#print axioms Tail.limit
#print axioms Tail.last
#print axioms exact_iff_last
end Piercing


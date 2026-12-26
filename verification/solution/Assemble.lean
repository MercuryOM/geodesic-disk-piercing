import Routes
import Transfer
open Set
open scoped ENNReal
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w : Plane} {ρ B : ℝ} {F : Plane → Plane}

def HasPlan (P : Set Plane) (c : ι → Plane) (r : ι → ℝ) (o : Plane) (ρ : ℝ)
    (F : Plane → Plane) :=
  ∃ K p f, Plan P K o p f (16*ρ) ∧ ∀ i, f (F (c i)) ≤ r i

/-- Unproved chapter inputs, kept explicit in the type of the reduction. -/
structure Chapters : Prop where
  A : ∀ {ι : Type} [Finite ι] {P c r o ρ B F u v w h},
    @Supported ι P c r o ρ B F u v w → GlobMin P c r o ρ h → 0 ≤ h →
    ((4*ρ ≤ B ∧ h ≤ 0.60) ∨ (3.2*ρ ≤ B ∧ B < 4*ρ ∧ h ≤ 1/4)) → HasPlan P c r o ρ F
  circle : ∀ {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane} {r : ι → ℝ} {o : Plane} {ρ : ℝ},
    SimpleRegion P → o ∈ P → 0 < ρ → Metric.closedBall o (4*ρ) ⊆ P →
    (∀ i, c i ∈ P) → (∀ i, 0 ≤ r i) → (∀ i j, d P (c i) (c j) ≤ r i + r j) →
    Deep P c r o ρ → ∃ a : ℝ, 5/2*ρ ≤ a ∧ a ≤ 14/5*ρ ∧
    ∃ p : Fin 3 → Plane, (∀ j, dist o (p j) = a) ∧
      ∀ i, r i < d P o (c i) → ∃ j, p j ∈ geoDisk P (c i) (r i)
  triangle : ∀ {ι : Type} [Finite ι] {P c r o ρ B F u v w},
    @Supported ι P c r o ρ B F u v w → ¬ GapPoint P c r o F u v →
    1/4 < gapK u v → gapK u v < 1/3 → ρ/gapK u v ≤ B → B < 4*ρ → HasPlan P c r o ρ F
  candidate : ∀ {ι : Type} [Finite ι] {P c r o ρ B F u v w},
    @Supported ι P c r o ρ B F u v w → 0 < gapK u v → gapK u v < 1/3 →
    B < 4*ρ → B < ρ/gapK u v → LocalSize P c r o ρ B F u v → GapPoint P c r o F u v
  extension : ∀ {ι : Type} [Finite ι] {P c r o ρ B F u v w h},
    @Supported ι P c r o ρ B F u v w → ¬ GapPoint P c r o F u v →
    0 < gapK u v → gapK u v < 0.13 → B < 4*ρ → B < ρ/gapK u v →
    GapMin P c r o ρ F u v h → gapK u v ≤ h → h < 19/44 →
    25*ρ/(11*(1-h)) < B → HasPlan P c r o ρ F

theorem via_failure [Finite ι] (ch : Chapters) (s : Supported P c r o ρ B F u v w)
    (fail : ¬ GapPoint P c r o F u v) : Pierces (fun i => geoDisk P (c i) (r i)) P 4 := by
  have m := s.minimum
  have hr (i : ι) := m.positive.le.trans (m.radii i)
  have solve : HasPlan P c r o ρ F → Pierces (fun i => geoDisk P (c i) (r i)) P 4 := by
    rintro ⟨K,p,f,h,lo⟩
    exact h.four m.region m.centers hr s.radial lo
  obtain ⟨kp,kt,cases'⟩ := route s fail
  rcases cases' with ⟨h,hm,hn,tr⟩|⟨b,dp⟩|⟨b,h,e⟩|⟨b,h,e⟩|⟨b,h,k,t,tm,tl,tu,bd⟩
  · exact solve (ch.A s hm hn tr)
  · have ball := (Metric.closedBall_subset_closedBall b).trans s.clearance.inner
    obtain ⟨a,_,hi,p,sp,hit⟩ := ch.circle m.region m.origin m.positive ball m.centers hr m.pairs dp
    refine ⟨Fin.cons o p,?_,?_⟩
    · intro j
      refine Fin.cases m.origin (fun j => ?_) j
      simp only [Fin.cons_succ]
      apply ball
      rw [Metric.mem_closedBall,dist_comm,sp]
      linarith [m.positive]
    intro i
    rcases le_or_gt (d P o (c i)) (r i) with a'|a'
    · refine ⟨0,(disk_iff m.region (m.centers i) (hr i)).mpr ⟨m.origin,?_⟩⟩
      exact (d_symm _ _ _).trans_le a'
    obtain ⟨j,hj⟩ := hit i a'
    exact ⟨j.succ,by simpa only [Fin.cons_succ] using hj⟩
  · exact solve (ch.triangle s fail h kt e b)
  · exact (fail (ch.candidate s kp kt b h e)).elim
  exact solve (ch.extension s fail kp k b h tm tl tu bd)

theorem finite_reduction [Finite ι] (ch : Chapters) (hp : SimpleRegion P)
    (hc : ∀ i, c i ∈ P) (hr : ∀ i, 0 ≤ r i) (hm : meetAll (fun i => geoDisk P (c i) (r i))) :
    Pierces (fun i => geoDisk P (c i) (r i)) P 4 := by
  by_cases all : ∃ p ∈ P, ∀ i, p ∈ geoDisk P (c i) (r i)
  · obtain ⟨p,h,e⟩ := all
    exact ⟨fun _ => p,fun _ => h,fun i => ⟨0,e i⟩⟩
  obtain ⟨o,ρ,m⟩ := minimize hp c r hc hr hm all
  obtain ⟨B,F,u,v,w,s⟩ := m.supported
  by_contra hn
  have each {a b x : Plane} (h : Supported P c r o ρ B F a b x) : GapPoint P c r o F a b :=
    of_not_not (fun e => hn (via_failure ch h e))
  exact hn (s.combine_gaps (each s) (each s.rotate) (each s.rotate.rotate))

theorem family_reduction (ch : Chapters) {J : Type*} (P : Set Plane) (polygon : SimpleRegion P)
    (c : J → Plane) (r : J → ℝ)
    (centers : ∀ i, c i ∈ P) (radii : ∀ i, 0 ≤ r i)
    (pairs : ∀ i j, i ≠ j → ∃ p ∈ P, lengthDist P (c i) p ≤ ENNReal.ofReal (r i) ∧
      lengthDist P (c j) p ≤ ENNReal.ofReal (r j)) :
    ∃ p : Fin 4 → P, ∀ i, ∃ k, lengthDist P (c i) (p k) ≤ ENNReal.ofReal (r i) := by
  have h : Pierces (fun i => geoDisk P (c i) (r i)) P 4 := by
    apply compact_piercing polygon.1 _ (fun i => (compact_disk polygon.1 (c i) (radii i)).isClosed)
    intro s
    let e := (Finite.equivFin (↥s)).symm
    have meet : meetAll (fun j => geoDisk P (c ↑(e j)) (r ↑(e j))) := by
      intro i j
      by_cases he : e i = e j
      · dsimp only
        rw [he]
        have m : c ↑(e j) ∈ geoDisk P (c ↑(e j)) (r ↑(e j)) :=
          ⟨centers _,by rw [length_self (centers _)];exact bot_le⟩
        exact ⟨_,m,m⟩
      obtain ⟨p,mem,a,b⟩ := pairs (e i).val (e j).val (fun h => he (Subtype.ext h))
      exact ⟨p,⟨mem,a⟩,mem,b⟩
    obtain ⟨p,mem,hit⟩ := finite_reduction (c:=fun j => c ↑(e j)) (r:=fun j => r ↑(e j))
      ch polygon (fun _ => centers _) (fun _ => radii _) meet
    refine ⟨p,mem,fun i => ?_⟩
    simpa using hit (e.symm i)
  obtain ⟨p,mem,hit⟩ := h
  refine ⟨fun j => ⟨p j,mem j⟩,?_⟩
  intro i
  obtain ⟨j,hj⟩ := hit i
  exact ⟨j,hj.2⟩

/-- Conditional only. The binders following ch and the conclusion are the expanded target. -/
theorem polygon_reduction (ch : Chapters) {ι : Type*} {n : ℕ} (P : Set (EuclideanSpace ℝ (Fin 2)))
    (compact : IsCompact P) (nonempty : (interior P).Nonempty)
    (filled : closure (interior P) = P) (hn : 3 ≤ n)
    (g : Polygon (EuclideanSpace ℝ (Fin 2)) n) (boundary : frontier P = g.boundary ℝ)
    (simple : ∀ i j (t u : ℝ), t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 →
      g.edgePath ℝ i t = g.edgePath ℝ j u → i = j ∧ t = u)
    (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ)
    (centers : ∀ i, c i ∈ P) (radii : ∀ i, 0 ≤ r i) :
    let δ := fun x y : EuclideanSpace ℝ (Fin 2) =>
      ⨅ γ : ℝ → EuclideanSpace ℝ (Fin 2), ⨅ _ : ContinuousOn γ (Icc 0 1) ∧
        MapsTo γ (Icc 0 1) P ∧ γ 0 = x ∧ γ 1 = y, eVariationOn γ (Icc 0 1)
    (∀ i j, i ≠ j → ∃ p ∈ P, δ (c i) p ≤ ENNReal.ofReal (r i) ∧
      δ (c j) p ≤ ENNReal.ofReal (r j)) →
    ∃ p : Fin 4 → P, ∀ i, ∃ k, δ (c i) (p k) ≤ ENNReal.ofReal (r i) :=
  family_reduction ch P ⟨compact,nonempty,filled,n,hn,g,boundary,simple⟩ c r centers radii

#print axioms polygon_reduction
end Piercing.Simplified

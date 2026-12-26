import Bridge
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
variable {ι : Type} {r : ι → ℝ} {X : ι → Plane} {f : Plane → ℝ}

/-- Extend the actual radius data by the infimum of distance cones.
    All valid Lipschitz lower bounds are retained, including at non-centers. -/
structure Envelope (X : ι → Plane) (r : ι → ℝ) (f : Plane → ℝ) : Prop where
  low : ∀ i, f (X i) ≤ r i
  lip : ∀ x y, f y ≤ f x+dist y x
  cone : ∀ x, ∃ i, f x = r i+dist x (X i)

theorem envelope [Finite ι] [Nonempty ι] (X : ι → Plane) (r : ι → ℝ) :
    ∃ f, Envelope X r f := by
  classical
  let _ := Fintype.ofFinite ι
  let g (x : Plane) (i : ι) := r i+dist x (X i)
  have all (x : Plane) : ∃ i, ∀ j, g x i ≤ g x j := by
    obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ (g x) Finset.univ_nonempty
    exact ⟨i,fun j => h j (Finset.mem_univ j)⟩
  choose i h using all
  refine ⟨fun x => g x (i x),?_,?_,fun x => ⟨i x,rfl⟩⟩
  · intro j
    simpa [g] using h (X j) j
  intro x y
  have le := h y (i x)
  unfold g at le ⊢
  linarith only [le,dist_triangle y x (X (i x))]

namespace Envelope
variable {ρ L A : ℝ} {a : Plane}
theorem constant (E : Envelope X r f) (h : ∀ i, ρ ≤ r i) (x : Plane) : ρ ≤ f x := by
  obtain ⟨i,eq⟩ := E.cone x
  rw [eq];exact (h i).trans (le_add_of_nonneg_right dist_nonneg)

theorem distance (E : Envelope X r f) (h : ∀ i, dist (X i) a ≤ r i+A)
    (x : Plane) : dist x a-A ≤ f x := by
  obtain ⟨i,eq⟩ := E.cone x
  linarith only [eq,h i,dist_triangle x (X i) a]

theorem support (E : Envelope X r f) (ha : ‖a‖ = 1)
    (h : ∀ i, ρ-⟪a,X i⟫ ≤ r i) (x : Plane) : ρ-⟪a,x⟫ ≤ f x := by
  obtain ⟨i,eq⟩ := E.cone x
  have s := real_inner_le_norm a (X i-x)
  rw [inner_sub_right,ha,one_mul,← dist_eq_norm,dist_comm] at s
  linarith only [eq,h i,s]

theorem rate (E : Envelope X r f) (hl : 0 ≤ L) (hh : L ≤ 1)
    (h : ∀ i, r i < ‖X i‖ → ρ+L*‖X i‖ ≤ r i)
    (x : Plane) : min ‖x‖ (ρ+L*‖x‖) ≤ f x := by
  obtain ⟨i,eq⟩ := E.cone x
  have s := norm_sub_norm_le x (X i)
  rw [← dist_eq_norm] at s
  rcases le_or_gt ‖X i‖ (r i) with u|u
  · exact le_trans (min_le_left _ _) (by linarith only [eq,s,u])
  apply le_trans (min_le_right _ _)
  have b : L*dist x (X i) ≤ dist x (X i) := mul_le_of_le_one_left dist_nonneg hh
  linarith only [eq,h i u,mul_le_mul_of_nonneg_left s hl,b]

end Envelope

namespace Chart
variable {C : Chart} {s : Layout} {r : ι → ℝ} {v : Plane}

theorem loss_regular (nt : s.R.tri = false) 
    (norm : ∀ u, ‖u‖-C.ρ ≤ f u)
    (virt : ∀ u, dist u ((C.ρ*s.R.A) • C.e)-C.ρ*s.R.A ≤ f u) : C.LossBound s f := by
  intro u n b t z hu _ _ hx _ hz d hd
  rcases hz with h|⟨_,h⟩
  · have a := norm (d • u)
    rw [h,mul_one]
    rwa [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg hd] at a
  rw [ite_eq_right (by simp [nt]),← hx] at h
  have lo := real_inner_le_norm u (d • u - (C.ρ*s.R.A) • C.e)
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,one_mul,← dist_eq_norm] at lo
  rw [h]
  unfold Xc
  linarith only [lo,virt (d • u)]

theorem east {p q x y : ℝ}
    (norm : ∀ u, ‖u‖-C.ρ ≤ f u)
    (ok : len (x-p) (y-q) ≤ -(p^2+q^2+1)/2+p*x+q*y) :
    C.ρ*len (x-p) (y-q) ≤ f (C.loc x y) := by
  have lo : len (x-p) (y-q)+1 ≤ len x y := by
    apply le_of_sq_le_sq _ (len_nn _ _)
    linarith only [ok,len_sq (x-p) (y-q),len_sq x y]
  have a := norm (C.loc x y)
  rw [loc_norm] at a
  linarith only [a,mul_le_mul_of_nonneg_left lo C.pos.le]

theorem west {p q x y A : ℝ} (ha : 0 < A) (hv : ‖v‖ = 1)
    (virt : ∀ u, dist u ((C.ρ*A) • v)-C.ρ*A ≤ f u)
    (ok : len (x-p) (y-q) ≤ -(p^2+q^2)/(2*A)+(p/A-C.Xc v)*x+(q/A-C.Yc v)*y) :
    C.ρ*len (x-p) (y-q) ≤ f (C.loc x y) := by
  have lo : len (x-p) (y-q)+A ≤ dist (C.chart x y) (A • v) := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_eq_norm,norm_sub_sq_real,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,C.local_norm,real_inner_comm v (C.chart x y),C.dot,
      (C.coord _ _).1,(C.coord _ _).2]
    field_simp at ok
    linarith only [ok,len_sq (x-p) (y-q),len_sq x y]
  have u := virt (C.loc x y)
  rw [loc,mul_smul,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_pos C.pos,← dist_eq_norm] at u
  unfold loc
  linarith only [u,mul_le_mul_of_nonneg_left lo C.pos.le]
end Chart
#print axioms envelope
#print axioms Chart.west
end Piercing.Simplified

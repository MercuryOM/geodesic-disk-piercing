import Sound
open Set
open scoped RealInnerProductSpace
namespace Piercing.Grid

noncomputable def ratio (P : Set Plane) (o c : Plane) (R ρ : ℝ) :=
  M*(R-ρ)/d P o c

structure Reference {ι : Type} (P : Set Plane) (c : ι → Plane) (R : ι → ℝ) (o : Plane)
    (ρ : ℝ) (F : Plane → Plane) (j : ι) (v : Plane) : Prop where
  unit : ‖v‖ = 1
  image : F (c j) = d P o (c j) • v
  positive : R j < d P o (c j)
  min : ∀ i, R i < d P o (c i) → ratio P o (c j) (R j) ρ ≤ ratio P o (c i) (R i) ρ

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B t : ℝ} {F : Plane → Plane} {i j : ι} {u v U V W : Plane} {r : Row}

theorem pick_reference [Finite ι] (s : Supported P c R o ρ B F U V W) :
    ∃ j v, Reference P c R o ρ F j v := by
  let A := {i | R i < d P o (c i)}
  obtain ⟨k,hk⟩ := s.first
  have h : A.Nonempty := ⟨k,by change R k < d P o (c k);linarith [hk.1,s.minimum.positive]⟩
  obtain ⟨j,hj,hm⟩ := (Set.toFinite A).exists_minimalFor (fun i => ratio P o (c i) (R i) ρ) A h
  obtain ⟨v,hv,he⟩ := s.minimum.direction s.radial (sub_pos.mpr hj)
  exact ⟨j,v,hv,he,hj,fun i hi => le_of_not_gt fun a =>
    a.not_ge (hm (show i ∈ A from hi) a.le)⟩

theorem ref_pos (m : Minimum P c R o ρ) (h : Reference P c R o ρ F j v) :
    0 < d P o (c j) := (m.positive.trans_le (m.radii j)).trans h.positive

theorem ratio_bounds (m : Minimum P c R o ρ) (h : Reference P c R o ρ F j v) :
    0 ≤ ratio P o (c j) (R j) ρ ∧ ratio P o (c j) (R j) ρ < M := by
  have e := ref_pos m h
  have a := base_pos
  refine ⟨div_nonneg (mul_nonneg a.le (sub_nonneg.mpr (m.radii j))) e.le,?_⟩
  exact (div_lt_iff₀ e).mpr (mul_lt_mul_of_pos_left (by linarith [h.positive,m.positive]) a)

structure Range (r : Row) (h : ℝ) : Prop where
  valid : Good r
  lo : (r.L:ℝ) ≤ h
  hi : h ≤ r.U

theorem range_high (m : Minimum P c R o ρ) (h : Reference P c R o ρ F j v)
    (g : Range r (ratio P o (c j) (R j) ρ)) :
    R j - ρ ≤ ((r.U:ℝ)/M)*d P o (c j) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ base_pos).mpr
  rw [mul_comm]
  exact (div_le_iff₀ (ref_pos m h)).mp g.hi

theorem range_low (m : Minimum P c R o ρ) (h : Reference P c R o ρ F j v)
    (g : Range r (ratio P o (c j) (R j) ρ)) (ht : 0 < t) (he : t*ρ = M) (i : ι) :
    min (M*(t*d P o (c i))) ((r.L:ℝ)*(t*d P o (c i))+M^2) ≤ M*(t*R i) := by
  rcases le_or_gt (d P o (c i)) (R i) with h'|h'
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h' ht.le) base_pos.le)
  have hd := (m.positive.trans_le (m.radii i)).trans h'
  have e := (le_div_iff₀ hd).mp (g.lo.trans (h.min i h'))
  apply min_le_of_right_le
  linarith only [mul_le_mul_of_nonneg_left e ht.le,congrArg (fun x => x*M) he]

theorem range_virtual (s : Supported P c R o ρ B F U V W) (h : Reference P c R o ρ F j v)
    (g : Range r (ratio P o (c j) (R j) ρ)) (ht : 0 < t) (he : t*ρ = M) :
    Virtual c R F v ((r.A:ℝ)/t) 0 := by
  have m := s.minimum
  have hz := sub_pos.mpr h.positive
  apply m.virtual_scaled s.radial h.unit h.image rfl hz.le
  have hd := ref_pos m h
  have h1 := (div_le_iff₀ hd).mp g.hi
  have h2 := mul_le_mul_of_nonneg_right g.valid.ratio hd.le
  have h3 := mul_le_mul_of_nonneg_left h1 g.valid.pos.le
  have h4 : M * d P o (c j) ≤ (r.A:ℝ)*(ρ + (d P o (c j)-R j)) := by
    apply le_of_mul_le_mul_left _ base_pos
    linarith only [h2,h3]
  rw [div_le_div_iff₀ (add_pos m.positive hz) ht]
  linarith only [h4,congrArg (fun y => y*d P o (c j)) he]

#print axioms pick_reference
#print axioms range_virtual
end Piercing.Grid


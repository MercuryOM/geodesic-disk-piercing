import Domain
open Set Filter
open scoped Topology
namespace Piercing.Simplified

def Nearest (p : Fin 4 → Plane) (x : Plane) (i : Fin 4) :=
  ∀ j, dist x (p i) ≤ dist x (p j)

def Edges (p : Fin 4 → Plane) (f : Plane → ℝ) : Prop :=
  ∀ x i j, i ≠ j → Nearest p x i → dist x (p i) = dist x (p j) → dist x (p i) ≤ f x

/-- The four-site estimate follows from the tied edges and an exterior estimate.
    No differentiability of the envelope or general position of the sites. -/
theorem from_edges {p : Fin 4 → Plane} {f : Plane → ℝ} {B : ℝ}
    (nonneg : ∀ x, 0 ≤ f x)
    (lip : ∀ x y, f y ≤ f x + dist y x)
    (edges : Edges p f)
    (outer : ∀ x : Plane, B ≤ ‖x‖ → ∃ i, dist x (p i) ≤ f x) :
    ∀ x, ∃ i, dist x (p i) ≤ f x := by
  intro x
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => dist x (p i))
    Finset.univ_nonempty
  by_contra! miss
  have dx := (nonneg x).trans_lt (miss i)
  have bx : ‖x‖ < B := lt_of_not_ge fun b => by
    obtain ⟨j,h⟩ := outer x b
    exact (miss j).not_ge h
  let L := (B+‖p i‖)/dist x (p i) + 1
  have lbig : B+‖p i‖ < L*dist x (p i) := by
    unfold L
    rw [add_mul,div_mul_cancel₀ _ dx.ne',one_mul]
    exact lt_add_of_pos_right _ dx
  have hl : 1 ≤ L := le_add_of_nonneg_left
    (div_nonneg (add_nonneg ((norm_nonneg _).trans bx.le) (norm_nonneg _)) dx.le)
  let y := fun t : ℝ => p i + t • (x-p i)
  have cont : Continuous y := by unfold y;fun_prop
  have one : y 1 = x := by simp [y]
  have length (t : ℝ) (ht : 1 ≤ t) : dist (y t) (p i) = t*dist x (p i) := by
    rw [show y t = p i+t • (x-p i) by rfl,dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans ht),dist_eq_norm]
  let S := Icc 1 L ∩ {t | ‖y t‖ ≤ B} ∩ ⋂ j, {t | dist (y t) (p i) ≤ dist (y t) (p j)}
  have cp : IsCompact S := by
    exact (isCompact_Icc.inter_right (isClosed_le cont.norm continuous_const)).inter_right
      (isClosed_iInter fun j => isClosed_le (cont.dist continuous_const) (cont.dist continuous_const))
  have mem : (1:ℝ) ∈ S := by
    refine ⟨⟨⟨le_rfl,hl⟩,show ‖y 1‖ ≤ B by rw [one];exact bx.le⟩,?_⟩
    exact mem_iInter.mpr fun j => (show dist (y 1) (p i) ≤ dist (y 1) (p j) by
      rw [one];exact hi j (Finset.mem_univ j))
  obtain ⟨t,⟨⟨⟨ht,ht'⟩,hb⟩,hm⟩,top⟩ := cp.exists_isGreatest ⟨1,mem⟩
  change ‖y t‖ ≤ B at hb
  have near : Nearest p (y t) i := fun j => mem_iInter.mp hm j
  have fail : f (y t) < dist (y t) (p i) := by
    have eq : dist (y t) x = (t-1)*dist x (p i) := by
      rw [dist_eq_norm,show y t-x = (t-1) • (x-p i) by unfold y;module,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht),dist_eq_norm]
    rw [length t ht]
    linarith only [miss i,lip x (y t),eq]
  have b : ‖y t‖ < B := hb.lt_of_ne fun h => by
    obtain ⟨j,hj⟩ := outer (y t) h.ge
    exact fail.not_ge ((near j).trans hj)
  have end_lt : t < L := ht'.lt_of_ne fun h => by
    have l := dist_triangle (y t) 0 (p i)
    rw [length t ht,dist_zero_right,dist_zero_left] at l
    rw [h] at b l
    linarith
  have ev : ∀ᶠ z in 𝓝 t, ∀ j, dist (y z) (p i) ≤ dist (y z) (p j) := by
    rw [eventually_all]
    intro j
    by_cases e : i=j
    · subst j; exact Eventually.of_forall fun _ => le_rfl
    have lt := (near j).lt_of_ne (fun he => fail.not_ge (edges _ _ _ e near he))
    exact ((isOpen_lt (cont.dist (continuous_const (y := p i)))
      (cont.dist (continuous_const (y := p j)))).eventually_mem lt).mono fun _ h => le_of_lt h
  have inc : ∀ᶠ z in 𝓝[>] t, t < z ∧ z < L ∧ ‖y z‖ < B ∧ Nearest p (y z) i := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds end_lt),
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt cont.norm continuous_const).mem_nhds b),
      ev.filter_mono nhdsWithin_le_nhds] with z hz hz' h1 h2
    exact ⟨hz,hz',h1,h2⟩
  obtain ⟨z,hz,hz',h1,h2⟩ := inc.exists
  exact hz.not_ge (top (show z ∈ S from
    ⟨⟨⟨ht.trans hz.le,hz'.le⟩,h1.le⟩,mem_iInter.mpr h2⟩))

#print axioms from_edges
end Piercing.Simplified


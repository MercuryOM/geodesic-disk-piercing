import Boxes
namespace Piercing.Grid

variable {r : Row} {b : Box} {x : ℤ} {D Y d R : ℝ}

theorem far_sound (g : Good r) (s : Spec r D Y d R) (w : Window b x D Y)
    (h : farTest r b x = true) : Hit r D Y r.K (r.K-(d-R)) := by
  have h0 : 0 ≤ (r.K:ℝ) := base_pos.le.trans g.hk
  apply hit_of_fits g w h0 (i := b.far)
  let p := (pair r b x b.far).1
  let k := (pair r b x b.far).2
  let T := min (M^2) ((r.A:ℝ)*(M+b.w))
  have e : M^2*((r.K:ℝ)^2+k) - 2*(r.K:ℝ)*M*p ≤ ((r.K:ℝ)*M-T)^2 := by
    unfold farTest need at h
    dsimp only at h
    unfold T M p k
    exact_mod_cast of_decide_eq_true h
  have hp : M*(d-R) ≤ T := by
    apply le_min
    · linarith only [mul_le_mul_of_nonneg_left s.first base_pos.le]
    exact s.extra.trans (mul_le_mul_of_nonneg_left (add_le_add_right w.hi _) g.pos.le)
  have hn : 0 ≤ (r.K:ℝ)*M-T := by
    have h1 : T ≤ M^2 := min_le_left _ _
    linarith only [h1,mul_le_mul_of_nonneg_right g.hk base_pos.le]
  exact e.trans (pow_le_pow_left₀ hn (show (r.K:ℝ)*M-T ≤ M*(r.K-(d-R)) by linarith only [hp]) 2)

theorem checked_boxes (g : Good r) (s : Spec r D Y d R) (hd : D ≤ M)
    (bs : List Box) (h : boxes r x bs = true) (hx : (x:ℝ) ≤ D) :
    (d ≤ r.K → Hit r D Y d R) ∧ Hit r D Y r.K (r.K-(d-R)) := by
  induction bs generalizing x with
  | nil => simp [boxes] at h
  | cons b bs ih =>
    simp only [boxes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases hw : D ≤ b.w
    · obtain ⟨⟨⟨h1,h2⟩,h3⟩,_⟩ := h
      obtain ⟨w,a⟩ := bound_box g s h1 hx hw
      refine ⟨fun h' => ?_,far_sound g s w h2⟩
      obtain ⟨i,hi⟩ := rays_sound a b.cuts h3 (by simpa using s.hd) h'
      exact hit_of_fits g w s.hd (i := i) hi
    rcases h.2 with h'|h'
    · exact (hw (hd.trans (by exact_mod_cast h'))).elim
    exact ih h' (le_of_not_ge hw)

theorem grid_sound {bs : List Box} (h : certified r bs = true) (s : Spec r D Y d R) :
    (d ≤ r.K → Hit r D Y d R) ∧ Hit r D Y r.K (r.K-(d-R)) := by
  rw [certified,Bool.and_eq_true] at h
  have he : -M ≤ D ∧ D ≤ M := by
    constructor <;> nlinarith only [s.dir,sq_nonneg Y,base_pos]
  apply checked_boxes (good_of_valid h.1) s he.2 bs h.2
  simpa [M] using he.1

#print axioms far_sound
#print axioms grid_sound
end Piercing.Grid

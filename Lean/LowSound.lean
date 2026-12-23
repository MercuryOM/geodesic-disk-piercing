import LowBox
namespace Piercing.Low
open Grid (base base_pos need Accept Fits)
variable {r : Row} {a : Box} {pos : Bool} {x : ℤ} {X Y d R : ℝ}

def Hit (r : Row) (X Y d R : ℝ) :=
  ∃ i : Fin 4, Accept (X*(r.site i).1 + Y*(r.site i).2)
    (((r.site i).1:ℝ)^2+((r.site i).2:ℝ)^2) d R

theorem site_fits (w : Window a pos x X Y) (hd : 0 ≤ d) {i : ℕ}
    (h : Fits (pair r a pos x i).1 (pair r a pos x i).2 d R) : Hit r X Y d R := by
  have lower {l u v : ℝ} (hl : l ≤ v) (hu : v ≤ u) (z : ℝ) :
      min (l*z) (u*z) ≤ v*z := by
    rcases le_total 0 z with hz|hz
    · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hl hz)
    exact min_le_of_right_le (mul_le_mul_of_nonpos_right hu hz)
  refine ⟨index i,?_⟩
  let q := r.site (index i)
  have e := add_le_add (lower w.xl w.xh q.1) (lower w.yl w.yh q.2)
  unfold Fits pair at h
  dsimp only at h
  push_cast at h
  unfold Accept
  exact le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left e
    (mul_nonneg (mul_nonneg (by norm_num) hd) base_pos.le)) _) h

theorem far_sound (s : Spec r X Y d R) (w : Window a pos x X Y)
    (hb : M ≤ (a.B:ℝ)) (h : farTest r a pos x = true) :
    Hit r X Y a.B (a.B-(d-R)) := by
  apply site_fits w (base_pos.le.trans hb) (i := a.far)
  let p := (pair r a pos x a.far).1
  let z := (pair r a pos x a.far).2
  let T := min (M^2) ((r.A:ℝ)*(M+a.w))
  have e : M^2*((a.B:ℝ)^2+z) - 2*(a.B:ℝ)*M*p ≤ ((a.B:ℝ)*M-T)^2 := by
    unfold farTest need at h
    dsimp only at h
    unfold T M p z
    exact_mod_cast of_decide_eq_true h
  have hp : M*(d-R) ≤ T := by
    apply le_min
    · linarith only [mul_le_mul_of_nonneg_left s.first base_pos.le]
    exact s.extra.trans (mul_le_mul_of_nonneg_left (add_le_add_right w.xh _) s.hp.le)
  have hn : 0 ≤ (a.B:ℝ)*M-T := by
    have h1 : T ≤ M^2 := min_le_left _ _
    linarith only [h1,mul_le_mul_of_nonneg_right hb base_pos.le]
  exact e.trans (pow_le_pow_left₀ hn (show (a.B:ℝ)*M-T ≤ M*(a.B-(d-R)) by linarith only [hp]) 2)

theorem cover (s : Spec r X Y d R)
    (bs : List Box) (h : boxes r pos x bs = true) (hx : (x:ℝ) ≤ X) (hu : X ≤ M)
    (sg : if pos then 0 ≤ Y else Y ≤ 0) :
    ∃ B : ℝ, Reach r X Y B ∧ (d ≤ B → Hit r X Y d R) ∧ Hit r X Y B (B-(d-R)) := by
  induction bs generalizing x with
  | nil => simp [boxes] at h
  | cons a bs ih =>
    simp only [boxes,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    by_cases hw : X ≤ a.w
    · obtain ⟨⟨⟨h1,h2⟩,h3⟩,_⟩ := h
      obtain ⟨w,g,reach⟩ := bounds s h1 hx hw sg
      refine ⟨a.B,reach,fun h' => ?_,far_sound s w reach.1 h2⟩
      obtain ⟨i,hi⟩ := rays_sound g a.cuts h3 (by simpa using s.hd) h'
      exact site_fits w s.hd (i := i) hi
    rcases h.2 with h'|h'
    · exact (hw (hu.trans (by exact_mod_cast h'))).elim
    exact ih h' (le_of_not_ge hw)

theorem sound (s : Spec r X Y d R) (h : Verified r) :
    ∃ B : ℝ, Reach r X Y B ∧ (d ≤ B → Hit r X Y d R) ∧ Hit r X Y B (B-(d-R)) := by
  obtain ⟨p,n,h⟩ := h
  rw [certified,Bool.and_eq_true,Bool.and_eq_true] at h
  have he : -M ≤ X ∧ X ≤ M := by
    constructor <;> nlinarith only [s.dir,sq_nonneg Y,base_pos]
  have lo : ((-base:ℤ):ℝ) ≤ X := by simpa [M] using he.1
  rcases le_total 0 Y with a|a
  · exact cover s p h.1.2 lo he.2 a
  exact cover s n h.2 lo he.2 a

#print axioms sound
end Piercing.Low

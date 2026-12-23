import Grid
open Set
namespace Piercing.Grid

def Fits (p k : ℤ) (d R : ℝ) :=
  M^2*(d^2+(k:ℝ))-2*d*M*p ≤ (M*R)^2

private theorem one_end {d p k P C : ℤ} (h : endpoint d p k P C = true) :
    (0:ℝ) ≤ (P:ℝ)*d+C ∧
    M^2*((d:ℝ)^2+k)-2*(d:ℝ)*M*p ≤ ((P:ℝ)*d+C)^2 := by
  unfold endpoint need at h
  exact_mod_cast of_decide_eq_true h

set_option maxHeartbeats 800000 in
theorem interpolate {l h p k P C : ℤ} {d R : ℝ}
    (e : ends l h p k P C = true) (hl : (l:ℝ) ≤ d) (hh : d ≤ (h:ℝ))
    (hs : (P:ℝ)^2 ≤ M^2) (hg : (P:ℝ)*d+C ≤ M*R) : Fits p k d R := by
  obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp e
  obtain ⟨al,bl⟩ := one_end a
  obtain ⟨ah,bh⟩ := one_end b
  have h0 : 0 ≤ (P:ℝ)*d+C := by
    rcases le_total 0 (P:ℝ) with hp|hp
    · exact al.trans (add_le_add_left (mul_le_mul_of_nonneg_left hl hp) _)
    exact ah.trans (add_le_add_left (mul_le_mul_of_nonpos_left hh hp) _)
  apply le_trans _ (pow_le_pow_left₀ h0 hg 2)
  rcases (hl.trans hh).eq_or_lt with e'|e'
  · rw [← hl.antisymm (hh.trans e'.ge)]
    exact bl
  have hp := sub_pos.mpr e'
  apply le_of_mul_le_mul_left _ hp
  have cert := mul_nonneg (sub_nonneg.mpr hs)
    (mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg (sub_nonneg.mpr hh) hp.le))
  linarith only [cert, mul_le_mul_of_nonneg_left bl (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_left bh (sub_nonneg.mpr hl)]

structure Bounds (r : Row) (b : Box) (d R : ℝ) : Prop where
  j : (b.J:ℝ)*d+M^2 ≤ M*R
  slopeJ : (b.J:ℝ)^2 ≤ M^2
  one : M*d-M^2 ≤ M*R
  low : min (M*d) ((r.L:ℝ)*d+M^2) ≤ M*R
  slopeL : (r.L:ℝ)^2 ≤ M^2
  near : (M*d-(r.A:ℝ)*b.w)^2 + ((r.A:ℝ)*b.Z)^2 ≤ (M*R+M*r.A)^2
  pos : 0 ≤ M*R+M*r.A

variable {r : Row} {b : Box} {x l : ℤ} {d R : ℝ}

private theorem virtual_line (H : Bounds r b d R) {P Q C : ℤ}
    (s : P^2+Q^2 ≤ base^2)
    (c : base*(C+r.A*base) ≤ Q*r.A*b.Z-P*r.A*b.w) :
    (P:ℝ)^2 ≤ M^2 ∧ (P:ℝ)*d+C ≤ M*R := by
  have h1 : (P:ℝ)^2+(Q:ℝ)^2 ≤ M^2 := by exact_mod_cast s
  have h2 : M*((C:ℝ)+(r.A:ℝ)*M) ≤ (Q:ℝ)*r.A*b.Z-(P:ℝ)*r.A*b.w := by exact_mod_cast c
  let u := M*d-(r.A:ℝ)*b.w
  let v := (r.A:ℝ)*b.Z
  have h3 : ((P:ℝ)*u+Q*v)^2 ≤ (M*(M*R+M*r.A))^2 := by
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ u^2+v^2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left H.near (sq_nonneg M)
    change M^2*(u^2+v^2) ≤ _ at h5
    rw [mul_pow]
    linarith only [h4,h5,sq_nonneg ((P:ℝ)*v-Q*u)]
  have h6 : (P:ℝ)*u+Q*v ≤ M*(M*R+M*r.A) := by
    nlinarith only [h3,mul_nonneg base_pos.le H.pos]
  refine ⟨by linarith only [h1,sq_nonneg (Q:ℝ)],?_⟩
  apply le_of_mul_le_mul_left _ base_pos
  unfold u v at h6
  linarith only [h2,h6]

theorem cut_sound (H : Bounds r b d R) (c : Cut) (hc : test r b x l c = true)
    (hl : (l:ℝ) ≤ d) (hh : d ≤ (c.stop:ℝ)) :
    Fits (pair r b x c.site).1 (pair r b x c.site).2 d R := by
  unfold test at hc
  obtain ⟨_,e⟩ := (Bool.and_eq_true _ _).mp hc

  split at e
  · exact interpolate e hl hh H.slopeJ (by push_cast;exact H.j)
  · exact interpolate e hl hh le_rfl (by push_cast;simpa [sub_eq_add_neg] using H.one)
  · obtain ⟨a,a'⟩ := (Bool.and_eq_true _ _).mp e
    rcases min_le_iff.mp H.low with hm|hm
    · exact interpolate a hl hh le_rfl (by simpa using hm)
    exact interpolate a' hl hh H.slopeL (by push_cast; exact hm)
  · obtain ⟨e1,e2⟩ := (Bool.and_eq_true _ _).mp e
    obtain ⟨s,h⟩ := of_decide_eq_true e1
    obtain ⟨gs,gh⟩ := virtual_line H s h
    exact interpolate e2 hl hh gs gh

theorem rays_sound (H : Bounds r b d R) (cs : List Cut) (hc : rays r b x l cs = true)
    (hl : (l:ℝ) ≤ d) (hh : d ≤ (r.K:ℝ)) :
    ∃ i, Fits (pair r b x i).1 (pair r b x i).2 d R := by
  induction cs generalizing l with
  | nil => simp [rays] at hc
  | cons c cs ih =>
    rw [rays,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
    rcases le_total d (c.stop:ℝ) with h|h
    · exact ⟨c.site,cut_sound H c hc.1 hl h⟩
    rcases hc.2 with h'|h'
    · exact ⟨c.site,cut_sound H c hc.1 hl (hh.trans (by exact_mod_cast h'))⟩
    exact ih h' h

#print axioms interpolate
#print axioms rays_sound
end Piercing.Grid


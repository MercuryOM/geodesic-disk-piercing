import MidMiss
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Mid
variable {l r H c t m p a ε b : ℝ}
variable {ι : Type} {P : Set Plane} {C : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {u v w x e y : Plane} {i j : ι}

theorem ratio (S : Supported P C R o ρ B F u v w)
    (hy : y ∈ activeSet P C R o ρ F) (hz : 0 < d P o (C i)-R i)
    (hi : F (C i) = d P o (C i) • x) :
    -⟪x,y⟫ ≤ Grid.hstar P o (C i) (R i) ρ := by
  have hd : 0 < d P o (C i) := by linarith only [hz,S.minimum.positive,S.minimum.radii i]
  rw [Grid.hstar,le_div_iff₀ hd]
  linarith only [S.projected hy hi]

theorem Test.hit (T : Test l r H c t m p a ε b)
    (S : Supported P C R o ρ B F u v w) (low : l*ρ ≤ B)
    (hi : F (C i) = d P o (C i) • x) (hx : ‖x‖ = 1) (he : ‖e‖ = 1)
    (hz : 0 < d P o (C i)-R i) (rat : H ≤ Grid.hstar P o (C i) (R i) ρ)
    (vis : Visible P o (o+(ρ/c) • e))
    (hy : y ∈ activeSet P C R o ρ F) (hd : det2 x y ≠ 0) (hf : InFan x y e)
    (hm : m ≤ -⟪y,e⟫) (guard : Guard P o e y ρ c) :
    o+(ρ/c) • e ∈ geoDisk P (C i) (R i) := by
  have g := S.minimum
  have hp := g.positive
  have hr := hp.le.trans (g.radii i)
  have ht' := div_pos hp T.pos
  have hy' := hy
  obtain ⟨j,hj⟩ := hy
  obtain ⟨f,G⟩ := hj.target_sweep g S.radial hz hx hi
  obtain ⟨q,hq,s,hs,hv,eq,heq⟩ := G.closed_crossing hd he hf
  have hq' : Passage P o q e s := ⟨hq,he,hs,hv,eq⟩
  have ep := add_sub_cancel_left o ((ρ/c) • e)
  rcases le_or_gt s (ρ/c) with h|h
  · by_contra miss
    have h1 := S.radial.project g.region g.origin (g.centers i) hq hx hi
    have h2 := S.radial.project g.region g.origin (g.centers j) hq hj.2.1 hj.2.2
    rw [hq'.image S.radial,real_inner_smul_right] at h1 h2
    have hb : d P (C i) q ≤ R i-ρ-(-⟪y,e⟫)*s := by linarith only [heq,G.meet,h2,hj.1]
    have sm := small_miss g.region (g.centers i) vis he eq ep hs.le h hr hb miss
    have z := div_pos hz hp
    obtain ⟨ang,lt⟩ := T.angle hp hs z hm sm (u := ⟪x,e⟫) (by
      rw [add_mul,div_mul_cancel₀ _ hp.ne']
      linarith only [h1,hb])
    have pos : 0 ≤ ⟪x,e⟫ := by
      linarith only [ang,T.start,mul_pos (T.pos.trans T.steep) z]
    have pr := projected hx hj.2.1 he hf T.mn T.neg hm pos lt.le
    exact miss (T.chord S low hi hx he hz ang.le rat (pr.trans (ratio S hy' hz hi)))
  apply large_crossing_hit g.region (g.centers i) g.origin hq hv eq ep ht' h.le hr
    (show d P o (C i)-R i = d P (C i) o-R i by rw [d_symm])
  have hpos := sub_nonneg.mpr ((one_le_div ht').mpr h.le)
  have hh : ρ*(s/(ρ/c)-1) = c*s-ρ := by have := T.pos;field_simp
  have hg := g.bound i
  rw [d_symm] at hg
  linarith only [hh,mul_le_mul_of_nonneg_right hg hpos,G.guard hj.1 hq' heq guard]

#print axioms Test.hit
end Piercing.Mid

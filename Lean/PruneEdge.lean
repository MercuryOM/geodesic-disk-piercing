import PruneAffine
open Set
open scoped RealInnerProductSpace
namespace Piercing.Prune
variable {ρ B R C S s t z d₀ U : ℝ}

theorem upright_false (hp : 0 < ρ) (u : Strip.Upright R C S s)
    (m : Miss (s*ρ) t d₀ z U) (b : Constraint (s*ρ) t z U ρ)
    (hi : 3.8 < R → ρ ≤ 0.58*d₀) : False := by
  have g := mul_le_of_le_one_right m.tp.le (abs_le.mp m.unit).2
  rcases u.size with h|⟨p,h⟩
  · rw [h] at b
    linarith only [b.1,b.2,m.pos,g]
  rw [h] at b m
  have tp : t < 1.1*ρ := by linarith only [b.1]
  have z1 : z < 0.1*ρ := by linarith only [b.2,g,tp]
  have u0 : 0 ≤ U := nonneg_of_mul_nonneg_right ((add_pos m.pos hp).le.trans b.2) m.tp
  have u1 : ρ ≤ 1.1*ρ*U := by
    linarith only [b.2,m.pos,mul_le_mul_of_nonneg_right tp.le u0]
  have l : 1.8*ρ ≤ 2.1*ρ*U-z := by linarith only [hp,u1,z1]
  linarith only [mul_le_mul_of_nonneg_left (hi p) hp.le,
    mul_le_mul_of_nonneg_left l (m.pos.le.trans m.le),m.failed,sq_nonneg z,sq_nonneg ρ]

variable {ι : Type} {P : Set Plane} {A : ι → Plane} {r : ι → ℝ} {o : Plane}
    {h : ℝ} {F : Plane → Plane} {u v w a x e y g q : Plane} {i j l : ι}

theorem upright_hit (last : Last P A r o ρ B F u v w j x i a h e R C S)
    (p : Strip.Upright R C S s)
    (mem : Long.Member P A r o F u v l y) (pass : Passage P o q g t)
    (ht : t ≤ s*ρ) (bound : d P (A l) q ≤ r l-ρ) :
    o+(s*ρ) • g ∈ geoDisk P (A l) (r l) := by
  have supp := last.hard.supported
  have m := supp.minimum
  have hp := m.positive
  have hb : s*ρ ≤ B := last.scale ▸ mul_le_mul_of_nonneg_right p.range.2.2.1.le hp.le
  by_contra out
  obtain ⟨Z,_,z,_,cases',miss,_,cons⟩ := witness m.region supp.clearance m.origin (m.centers l)
    mem.1 (hp.le.trans (m.radii l)) pass ht hb hp.le bound out
  apply upright_false hp p miss (cons ρ bound)
  intro big
  rcases cases' with ⟨_,_,_,eq⟩|eq
  · rw [← eq]
    have h0 : 0.42 < h := by
      have a' := last.ratios_local
      unfold Low.Stairs at a'
      exact a'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by linarith only [big])
    have dp : 0 < d P o (A l) := by linarith only [mem.1,hp,m.radii l]
    have low := h0.trans_le (last.localRef.min l y mem)
    rw [Grid.hstar,lt_div_iff₀ dp] at low
    linarith only [mem.1,low]
  rw [eq,← last.scale]
  linarith only [mul_lt_mul_of_pos_right big hp,hp]

#print axioms upright_hit
end Piercing.Prune


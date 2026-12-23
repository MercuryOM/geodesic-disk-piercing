import CellBase
namespace Piercing.Cells
open Strip (scale Tile Tree)
open Strip (un positive)
open Piercing.Right (Params Near Far Counter)
variable {t : Tile} {p : Row} {R C S h l c f Z D d z U V X Y k L : ℝ}

theorem quad {r P x y d l : ℝ} (pp : 0 ≤ P) (pu : P ≤ r) (lo : x ≤ l) (hi : l ≤ y)
    (ok : let K := 2*(d+r-M)
          let a := 2*P-y
          let b := 2*P-x
          let m := r^2+(r-M)*(2*d+r-M)-a*P
          0 < d ∧ 0 ≤ K ∧ a^2 ≤ K^2 ∧ b^2 ≤ K^2 ∧
          (m ≤ 0 ∨ m^2 ≤ (K^2-max (a^2) (b^2))*(r^2-P^2))) :
    Long.Test M l P r d := by
  obtain ⟨dp,kp,aa,bb,h⟩ := ok
  have top : (2*P-l)^2 ≤ max ((2*P-y)^2) ((2*P-x)^2) := by
    rcases le_total 0 (2*P-l) with g|g
    · exact le_max_of_le_right (pow_le_pow_left₀ g (by linarith) 2)
    apply le_max_of_le_left
    rw [← neg_sq,← neg_sq (2*P-y)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a := pow_le_pow_left₀ pp pu 2
  refine ⟨dp,kp,top.trans (max_le aa bb),a,?_⟩
  have q := mul_le_mul_of_nonneg_right hi pp
  rcases h with g|g
  · left;linarith only [g,q]
  rcases le_total (r^2+(r-M)*(2*d+r-M)) ((2*P-l)*P) with w|w
  · exact Or.inl w
  right
  apply le_trans _ (g.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left top _) (sub_nonneg.mpr a)))
  exact pow_le_pow_left₀ (sub_nonneg.mpr w) (by linarith only [q]) 2

set_option maxHeartbeats 1600000 in
theorem untest {l P r d : ℝ} (g : Long.Test M (l*M) (P*M) (r*M) (d*M)) :
    Long.Test 1 l P r d := by
  have mp := positive
  obtain ⟨a,b,c,d',e⟩ := g
  refine ⟨pos_of_mul_pos_left a mp.le,?_,?_,?_,?_⟩
  · apply nonneg_of_mul_nonneg_left _ mp
    linarith only [b]
  · apply le_of_mul_le_mul_right _ (pow_pos mp 2)
    linarith only [c]
  · apply le_of_mul_le_mul_right _ (pow_pos mp 2)
    linarith only [d']
  rcases e with g|g
  · left;apply le_of_mul_le_mul_right _ (pow_pos mp 2);linarith only [g]
  right;apply le_of_mul_le_mul_right _ (pow_pos mp 4)
  linarith only [g]

theorem Fit.tested {d : ℤ} (s : Fit t p R C S h l c f) (g : test t p d = true) :
    Long.Test 1 l (un p.P) (un t.b) (un d) := by
  have eq (a : ℤ) : un a*M = a := div_mul_cancel₀ _ positive.ne'
  have b := mul_le_mul_of_nonneg_right s.ls positive.le
  have a := mul_le_mul_of_nonneg_right s.lS positive.le
  have y := mul_le_mul_of_nonneg_right s.ph positive.le
  have x := mul_nonneg s.pp positive.le
  change un p.s*M ≤ l*M at b
  change l*M ≤ un p.S*M at a
  change un p.P*M ≤ un t.b*M at y
  change 0 ≤ un p.P*M at x
  rw [eq] at a b x
  rw [eq,eq] at y
  apply untest
  rw [eq,eq,eq]
  apply quad x y b a
  unfold test at g
  dsimp only
  unfold M
  exact_mod_cast of_decide_eq_true g

theorem direct_done (s : Fit t p R C S h l c f) (g : direct t p = true)
    (e : Near R C S h l c f (un t.b) (un p.P) ∨ Far R l c (un t.b) (un p.P)) : False := by
  rw [direct,Bool.and_eq_true,decide_eq_true_eq] at g
  have test := s.tested g.2
  have mp := positive
  have low : un p.D ≤ R :=
    (div_le_div_of_nonneg_right (Int.cast_le.mpr g.1.1) mp.le).trans s.ra
  rcases e with n|n
  · obtain ⟨t',d,z,_,_,_,_,_,_,m,_,_,r,_,_,_,_,_,_,fail⟩ := n
    have dp := m.1.pos.trans_le m.1.le
    have q : un p.D*(1-un t.h) ≤ 1 := by
      have h : (p.D:ℝ)*(M-t.h) ≤ M^2 := by exact_mod_cast g.1.2
      unfold un;field_simp;linarith only [h]
    have q' := mul_le_mul_of_nonneg_left (sub_le_sub_left s.hl 1) test.1.le
    have f' := fail _ test
    have pos : 0 < 1-h := pos_of_mul_pos_right ((by linarith only [m.1.pos] : 0 < 1+z).trans_le r) dp.le
    linarith only [mul_lt_mul_of_pos_right f' pos,mul_nonneg m.1.pos.le s.hp,q',q,r]
  exact (n.2 _ test).not_ge low

#print axioms Fit.tested
#print axioms direct_done
end Piercing.Cells


import StripLast
open Set
open scoped RealInnerProductSpace
namespace Piercing.Prune

structure Miss (s t d z U : ℝ) : Prop where
  tp : 0 < t
  small : t < s
  pos : 0 < z
  le : z ≤ d
  unit : |U| ≤ 1
  failed : 2*d*(s*U-z) < s^2-z^2

def Constraint (s t z U m : ℝ) : Prop := t+m < s ∧ z+m ≤ t*U

variable {s t r ρ B c m : ℝ} {P : Set Plane} {o a e q Z : Plane}

theorem chord (he : ‖e‖ = 1) (ray : q-o = t • e) (tp : 0 < t) (ts : t ≤ s)
    (zp : 0 < dist o Z-r) (rp : 0 ≤ r) (miss : r < dist (o+s • e) Z)
    (bound : ∃ m : ℝ, 0 ≤ m ∧ dist q Z ≤ r-m) :
    Miss s t (dist o Z) (dist o Z-r) ⟪e,unitDir o Z⟫ ∧
    ∀ m : ℝ, dist q Z ≤ r-m → Constraint s t (dist o Z-r) ⟪e,unitDir o Z⟫ m := by
  have dp : 0 < dist o Z := by linarith only [zp,rp]
  have ne := Ne.symm (dist_pos.mp dp)
  have hu := norm_unit ne
  have f : dist (o+s • e) q = s-t := by
    rw [← dist_sub_right _ _ o,add_sub_cancel_left,ray,dist_eq_norm,← sub_smul,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr ts),he,mul_one]
  have all (m : ℝ) (b : dist q Z ≤ r-m) :
      Constraint s t (dist o Z-r) ⟪e,unitDir o Z⟫ m := by
    have h := dist_triangle (o+s • e) q Z
    rw [f] at h
    have k := real_inner_le_norm ((Z-o)-(q-o)) (unitDir o Z)
    rw [inner_sub_left,ray,real_inner_smul_left,← dir_mul ne,real_inner_smul_left,
      real_inner_self_eq_norm_sq,hu,one_pow,mul_one,mul_one,dir_mul ne,← ray,
      sub_sub_sub_cancel_right,← dist_eq_norm,dist_comm Z q] at k
    exact ⟨by linarith only [miss,h,b],by linarith only [k,b]⟩
  obtain ⟨m,hm,bd⟩ := bound
  refine ⟨⟨tp,by linarith only [(all m bd).1,hm],zp,by linarith only [rp],?_,?_⟩,all⟩
  · simpa only [he,hu,mul_one] using abs_real_inner_le_norm e (unitDir o Z)
  have sq := pow_lt_pow_left₀ miss rp (show (2:ℕ) ≠ 0 by decide)
  rw [← dist_sub_right _ _ o,add_sub_cancel_left,← dir_mul ne,dist_eq_norm,norm_sub_sq_real,
    Grid.norm_axis he,Grid.norm_axis hu,real_inner_smul_left,real_inner_smul_right] at sq
  linarith only [sq]

theorem witness (g : SimpleRegion P) (cl : Clearance P o ρ B) (ho : o ∈ P)
    (ha : a ∈ P) (hz : 0 < d P o a-r) (hr : 0 ≤ r)
    (h : Passage P o q e t) (hs : t ≤ s) (hb : s ≤ B)
    (hm : 0 ≤ m) (hq : d P a q ≤ r-m) (miss : o+s • e ∉ geoDisk P a r) :
    ∃ Z ∈ P, ∃ z : ℝ, d P o a-r ≤ z ∧
      (Z = a ∧ z = d P o a-r ∧ dist o Z ≤ B ∧ d P o a = dist o Z ∨ dist o Z = B) ∧
      Miss s t (dist o Z) z ⟪e,unitDir o Z⟫ ∧
      (∀ m : ℝ, 0 ≤ m → d P a q ≤ r-m → Long.F s t m (dist o Z) (dist o Z-z) < 0) ∧
      ∀ m : ℝ, d P a q ≤ r-m → Constraint s t z ⟪e,unitDir o Z⟫ m := by
  obtain ⟨Z,hzP,hzB,es,alt⟩ := Long.cut g cl ha h (hs.trans hb)
  have hp : dist o (o+s • e) ≤ B := by
    rwa [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,h.unit,mul_one,Real.norm_eq_abs,
      abs_of_nonneg (h.pos.le.trans hs)]
  have vz := Long.see cl hp hzB
  have pP : o+s • e ∈ P := by simpa using vz start_mem
  have vz' := Long.see cl (show dist o o ≤ B by rw [dist_self];exact h.pos.le.trans (hs.trans hb)) hzB
  let r' := r-d P Z a
  have lo : d P o a-r ≤ dist o Z-r' := by
    unfold r'
    rw [← vz'.eq_dist]
    linarith only [d_triangle g ho hzP ha]
  have bd (m : ℝ) (b : d P a q ≤ r-m) : dist q Z ≤ r'-m := by
    unfold r'
    rw [d_symm P q a] at es
    linarith only [es,b]
  have rp : 0 ≤ r' := by linarith only [hm,bd m hq,dist_nonneg (x := q) (y := Z)]
  have out : r' < dist (o+s • e) Z := by
    by_contra! le
    apply miss
    apply (disk_iff g ha hr).mpr
    rw [← vz.eq_dist,d_symm] at le
    unfold r' at le
    have tr := d_triangle g ha hzP pP
    rw [d_symm P a Z] at tr
    exact ⟨pP,by linarith only [le,tr]⟩
  obtain ⟨u,v⟩ := chord h.unit h.ray h.pos hs (hz.trans_le lo) rp out ⟨m,hm,bd m hq⟩
  refine ⟨Z,hzP,dist o Z-r',lo,?_,u,?_,fun m b => v m (bd m b)⟩
  swap
  · intro y hy g
    rw [sub_sub_cancel]
    exact lt_of_not_ge (fun positive => out.not_ge (Long.via_chord h.unit h.ray
      (add_sub_cancel_left o (s • e)) h.pos hs hy (bd y g) positive))
  rcases alt with p|p
  · left
    refine ⟨p,?_,hzB,by rw [p] at vz' ⊢;exact vz'.eq_dist⟩
    unfold r';rw [← vz'.eq_dist,p,d_self ha,sub_zero]
  exact .inr p

#print axioms witness
end Piercing.Prune



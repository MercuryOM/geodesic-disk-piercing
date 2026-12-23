import Opposite
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

variable {A : Room} {C E : Target A} {σ q t b φ : ℝ}

structure Boost (C E : Target A) (σ q t : ℝ) : Prop extends Against C E σ q where
  zero : 0 ≤ t
  upper : t ≤ C.z
  heavy : 5/16 ≤ C.z
  tight : q ≤ 5.1+34.5*t+11.5*E.z

theorem Boost.short (h : Boost C E σ q t) : q < 60 := by linarith [h.tight,h.upper,C.le,E.le]

theorem Boost.cap_pos (h : Boost C E σ q t) : 0 < cap t E.z := by
  unfold cap;linarith [h.zero,E.hz]

theorem Boost.first (h : Boost C E σ q t) :
    reach t C.z*(1-co q) < C.z+E.z := by
  have e := cap_angle h.zero E.hz.le h.pos h.tight
  exact (mul_le_mul_of_nonneg_left e.2 (reach_pos h.zero C.hz.le C.le).le).trans_lt
    (end_bounds h.zero h.heavy h.upper C.le E.hz.le E.le).1

theorem Boost.long (h : Boost C E σ q t) :
    reach t C.z * A.ρ ≤ d A.P A.o C.c := by
  have e := h.meet.tip
  rw [h.toAgainst.dot] at e
  by_contra! he
  have ho : 0 ≤ 1-co q := sub_nonneg.mpr (cos_le_one _)
  linarith only [e,mul_le_mul_of_nonneg_right he.le ho,mul_lt_mul_of_pos_right h.first A.pos]

theorem Boost.near (h : Boost C E σ q t) (hb : 0 < b) (ht : b < reach t C.z) :
    ∀ᶠ p in 𝓝 (b • C.u), 0 < σ*det2 p E.u ∧ ⟪C.u+E.u,p⟫ < C.z+E.z := by
  have e := h.toAgainst.orient (by linarith [h.short])
  have h1 : 0 < σ*det2 (b • C.u) E.u := by rw [det_smul_l,mul_left_comm];exact mul_pos hb e
  have h2 : ⟪C.u+E.u,b • C.u⟫ < C.z+E.z := by
    rw [real_inner_smul_right,inner_add_left,real_inner_self_eq_norm_sq,C.hu,one_pow,
      real_inner_comm C.u E.u,h.toAgainst.dot,← sub_eq_add_neg]
    exact (mul_le_mul_of_nonneg_right ht.le (sub_nonneg.mpr (cos_le_one _))).trans_lt h.first
  have hc : Continuous (fun p : Plane => σ*det2 p E.u) := by unfold det2;fun_prop
  have hc' : Continuous (fun p : Plane => ⟪C.u+E.u,p⟫) := by fun_prop
  exact ((isOpen_lt (f := fun _ => (0:ℝ)) continuous_const hc).eventually_mem h1).and
    ((isOpen_lt (g := fun _ => C.z+E.z) hc' continuous_const).eventually_mem h2)

theorem boost_inside {G : Target A} {r : ℝ}
    (h : Boost C E 1 q t) (g : Boost C G (-1) r t)
    (hb : 0 ≤ b) (ht : b < reach t C.z) : loc A (b • C.u) ∈ interior A.P := by
  rcases hb.eq_or_lt with e|e
  · apply A.inside;rw [← e,zero_smul,norm_zero];norm_num
  have hd := h.toAgainst.orient (by linarith [h.short])
  have gd := g.toAgainst.orient (by linarith [g.short])
  have hmem : ∀ᶠ p in 𝓝 (b • C.u), loc A p ∈ A.P := by
    filter_upwards [h.near e ht,g.near e ht] with p hp gp
    rcases le_total 0 (det2 C.u p) with h'|h'
    · exact h.meet.force (h.toAgainst.indep (by linarith [h.short]))
        ((fan_iff (show 0 < det2 C.u E.u by linarith)).mpr ⟨h',by linarith [hp.1]⟩) hp.2
    apply g.meet.force (g.toAgainst.indep (by linarith [g.short])) _ gp.2
    have hgp : 0 < det2 G.u C.u := by rw [det_flip];linarith
    exact (InFan.right _ _).nest (InFan.left _ _)
      ((fan_iff hgp).mpr ⟨by rw [det_flip];linarith [gp.1],by rw [det_flip];linarith⟩)
  let f := fun p : Plane => A.ρ⁻¹ • (p-A.o)
  have hc : Continuous f := by unfold f;fun_prop
  have eq : f (loc A (b • C.u)) = b • C.u := by
    unfold f loc;rw [add_sub_cancel_left,inv_smul_smul₀ A.pos.ne']
  have hg := (hc.tendsto (loc A (b • C.u)))
  rw [eq] at hg
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hg.eventually hmem] with p hp
  unfold loc f at hp
  rwa [smul_inv_smul₀ A.pos.ne',add_sub_cancel] at hp

theorem Boost.segment (h : Boost C E σ q t) (hl : 0 ≤ φ) (hm : φ ≤ 60)
    (l : ℝ) (hl' : l ∈ timeSet) : loc A (Pt C (reach t C.z) (σ*φ) l) ∈ A.P := by
  let b := reach t C.z
  have hb : 0 < b := reach_pos h.zero C.hz.le C.le
  by_cases hn : ‖Pt C b (σ*φ) l‖ ≤ 4
  · exact A.mem hn
  have hf := h.toAgainst.fan hl (by linarith [h.short]) (by linarith [h.short])
  have hf1 := ((InFan.left C.u E.u).smul hb.le).mix
    (hf.smul (show (0:ℝ) ≤ 2.5 by norm_num)) (sub_nonneg.mpr hl'.2) hl'.1
  apply h.meet.force (h.toAgainst.indep (by linarith [h.short])) hf1
  have hn' : ‖C.u+E.u‖ ≤ cap t E.z := by
    have hq := (cap_angle h.zero E.hz.le h.pos h.tight).2
    have hh := norm_add_sq_real C.u E.u
    rw [C.hu,E.hu,h.toAgainst.dot] at hh
    nlinarith only [hh,hq,h.cap_pos]
  have hu := real_inner_le_norm (C.u+E.u) (rot C.u (σ*φ))
  rw [unit C.hu,mul_one] at hu
  have hv : ⟪C.u+E.u,C.u⟫ ≤ (cap t E.z)^2/2 := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,C.hu,one_pow,
      real_inner_comm C.u E.u,h.toAgainst.dot,← sub_eq_add_neg]
    exact (cap_angle h.zero E.hz.le h.pos h.tight).2
  obtain ⟨hV,hT⟩ := end_bounds h.zero h.heavy h.upper C.le E.hz.le E.le
  have far := (le_of_not_ge hn).trans (pt_norm C hl' hb.le (σ*φ))
  apply outer_test hV hT hl'.1 hl'.2 far
  change ⟪C.u+E.u,(1-l) • (b • C.u) + l • ((2.5:ℝ) • rot C.u (σ*φ))⟫ ≤ _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hb.le) (sub_nonneg.mpr hl'.2))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu.trans hn') (by norm_num)) hl'.1)

end Piercing.Inside


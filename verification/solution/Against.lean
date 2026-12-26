import CircleData
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Piercing.Inside

variable {A : Room} {C E : Target A} {σ q φ : ℝ}

structure Against (C E : Target A) (σ q : ℝ) : Prop where
  meet : Meets C E
  sign : SignOK σ
  pos : 0 < q
  le : q ≤ 180
  eq : E.u = rot C.u (σ*(180-q))

theorem Meets.against (h : Meets C E) : ∃ σ q, Against C E σ q := by
  obtain ⟨f,hf⟩ := h.sweep
  obtain ⟨s,t,hs,ht,ht',e⟩ := signed_repr C.hu E.hu hf.not_antipodal
  refine ⟨-s,t,h,?_,ht,ht',?_⟩
  · unfold SignOK;rcases hs with rfl|rfl <;> norm_num
  rw [e]
  rcases hs with rfl|rfl
  · rw [show -(1:ℝ)*(180-t)=1*t-360+180 by ring,rot_half]
    have h1 := rot_period C.u (1*t-360)
    rw [sub_add_cancel] at h1
    rw [h1]
  rw [show -(-1:ℝ)*(180-t)=(-1)*t+180 by ring,rot_half]

theorem si_sign (h : SignOK σ) (x : ℝ) : si (σ*x) = σ*si x := by
  rcases h with rfl|rfl <;> simp
theorem co_sign (h : SignOK σ) (x : ℝ) : co (σ*x) = co x := by
  rcases h with rfl|rfl <;> simp
theorem co_rev (x : ℝ) : co (180-x) = -co x := by
  rw [co,show rad (180-x)=π-rad x by unfold rad;ring,cos_pi_sub];rfl

theorem Against.dot (h : Against C E σ q) : ⟪C.u,E.u⟫ = -co q := by
  rw [h.eq,dot_rot C.hu,co_sign h.sign,co_rev]

theorem Against.orient (h : Against C E σ q) (hq : q < 180) :
    0 < σ*det2 C.u E.u := by
  rw [h.eq,det_rot C.hu,si_sign h.sign]
  have hp := si_pos (show 0 < 180-q by linarith) (by linarith [h.pos])
  rcases h.sign with e|e <;> rw [e] <;> linarith

theorem Against.indep (h : Against C E σ q) (hq : q < 180) : det2 C.u E.u ≠ 0 := by
  intro he
  have hh := h.orient hq
  rw [he,mul_zero] at hh
  exact lt_irrefl _ hh

theorem Against.fan (h : Against C E σ q) (hφ : 0 ≤ φ) (hm : φ+q ≤ 180)
    (hq : q < 180) : InFan C.u E.u (rot C.u (σ*φ)) := by
  have e := h.orient hq
  have a : det2 C.u (rot C.u (σ*φ)) = σ*si φ := by rw [det_rot C.hu,si_sign h.sign]
  have b : det2 (rot C.u (σ*φ)) E.u = σ*si (180-q-φ) := by
    rw [h.eq,det_rot2 C.hu,← mul_sub,si_sign h.sign]
  have p := si_nn hφ (by linarith [h.pos])
  have p' := si_nn (show 0 ≤ 180-q-φ by linarith) (by linarith [h.pos])
  rcases h.sign with eq|eq
  · rw [eq] at a b e ⊢
    exact (fan_iff (by linarith : 0 < det2 C.u E.u)).mpr ⟨by linarith,by linarith⟩
  rw [eq] at a b e ⊢
  have h' : 0 < det2 E.u C.u := by rw [det_flip];linarith
  apply (InFan.right C.u E.u).nest (InFan.left C.u E.u)
  exact (fan_iff h').mpr ⟨by rw [det_flip];linarith,by rw [det_flip];linarith⟩

theorem Against.opp_dot (h : Against C E σ q) (φ : ℝ) :
    ⟪E.u,rot C.u (σ*φ)⟫ = -co (φ+q) := by
  rw [h.eq,real_inner_comm,dot_rot2 C.hu,← mul_sub,co_sign h.sign,
    show 180-q-φ=180-(φ+q) by ring,co_rev]

end Piercing.Inside

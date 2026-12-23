import PruneLimit
open Set
open scoped RealInnerProductSpace
namespace Piercing.Prune
variable {P : Set Plane} {o a b u v j e q n m : Plane} {F : Plane → Plane}
  {f : ℝ → Plane} {ρ B r s t E c σ : ℝ}

theorem stop (G : Sweep P o a b u v r s F f)
    (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (hp : 0 < B) (fan : Between e v j ∨ (j = e ∧ t ≤ B)) (cut : Limit P o j B ρ) :
    Stop e v j B t (d P b q-d P o b) := by
  rcases fan with y|⟨rfl,y⟩
  · exact limit_stop G h eq hp y cut
  have p := G.radial.project G.region G.base G.right h.mem G.unitV G.dirV
  rw [h.image G.radial,real_inner_smul_right] at p
  exact ⟨t,h.pos.le,y,by rw [dist_self];linarith only [p]⟩

theorem Stop.project (g : Stop e v j B t E) (ht : 0 ≤ t)
    (hn : ‖n‖ ≤ 1) (hc : c ≤ ⟪n,e⟫) (ok : B*⟪n+v,j⟫ ≤ 2*ρ)
    (hp : 0 < ρ) : c*t-2*ρ ≤ E := by
  obtain ⟨k,hk,le,w⟩ := g
  have h := real_inner_le_norm n (t • e-k • j)
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,← dist_eq_norm] at h
  have h1 := h.trans (mul_le_of_le_one_left dist_nonneg hn)
  have h2 : k*⟪n+v,j⟫ ≤ 2*ρ := by
    rcases le_total 0 ⟪n+v,j⟫ with b|b
    · exact (mul_le_mul_of_nonneg_right le b).trans ok
    exact (mul_nonpos_of_nonneg_of_nonpos hk b).trans (by linarith)
  rw [inner_add_left] at h2
  linarith only [w,h1,h2,mul_le_mul_of_nonneg_left hc ht]

theorem Stop.radical (g : Stop e v j B t E) (he : ‖e‖ = 1) (hj : ‖j‖ = 1) (hv : ‖v‖ = 1)
    (ht : 0 ≤ t) {Z A : ℝ} (hz : B ≤ Z) (top : Z*⟪e,j⟫ ≤ A) :
    Real.sqrt (Z^2+t^2-2*t*A)-Z ≤ E := by
  obtain ⟨k,hk,le,w⟩ := g
  have b : dist (k • j) (Z • j) = Z-k := by
    rw [dist_comm,dist_eq_norm,← sub_smul,norm_smul,hj,mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr (le.trans hz))]
  have h : Real.sqrt (Z^2+t^2-2*t*A) ≤ dist (t • e) (Z • j) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨dist_nonneg,?_⟩
    rw [dist_eq_norm,norm_sub_sq_real,Grid.norm_axis he,Grid.norm_axis hj,
      real_inner_smul_left,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left top ht]
  have hi := real_inner_le_norm v j
  rw [hv,hj,mul_one] at hi
  linarith only [mul_le_mul_of_nonneg_left hi hk,w,b,h,dist_triangle (t • e) (k • j) (Z • j)]

theorem Stop.path (g : Stop e v j B t E) (G : Sweep P o a b u v r s F f)
    (h : Passage P o q e t) (eq : d P a q+d P b q = d P a b)
    (cost : E = d P b q-d P o b) (hs : d P o b-s = ρ)
    (hj : ‖j‖ = 1) (hm : ‖m‖ = 1) (sg : |σ| = 1) (co : 0 ≤ ⟪j,m⟫)
    (si : 0 ≤ σ*det2 m j) (cv : ⟪v,j⟫ ≤ ⟪j,m⟫) :
    ∃ k L, Path B ⟪j,m⟫ (σ*det2 m j) ⟪u,m⟫ (σ*det2 m u)
      (d P o a) k (d P o a-r) ρ L := by
  obtain ⟨k,hk,le,w⟩ := g
  let L := dist (k • j) (d P o a • u)
  have sq : σ^2 = 1 := by rw [← sq_abs,sg,one_pow]
  have norm {x : Plane} (hx : ‖x‖ = 1) : ⟪x,m⟫^2+(σ*det2 m x)^2 = 1 := by
    rw [mul_pow,sq,one_mul,add_comm];exact unit_lagrange hx hm
  refine ⟨k,L,norm hj,norm G.unitU,si,co,hk,le,dist_nonneg,?_,?_⟩
  · unfold L
    rw [dist_eq_norm,norm_sub_sq_real,Grid.norm_axis hj,Grid.norm_axis G.unitU,
      real_inner_smul_left,real_inner_smul_right,dot_frame j u hm]
    linarith only [congrArg (fun z => k^2*z) (norm hj),
      congrArg (fun z => d P o a ^2*z) (norm G.unitU),
      congrArg (fun z => (k*d P o a*det2 m j*det2 m u)*z) sq]
  have c := G.radial.nonexpansive G.region G.base G.left h.mem
  rw [G.dirU,h.image G.radial] at c
  have y := dist_triangle (d P o a • u) (t • e) (k • j)
  rw [dist_comm (d P o a • u) (k • j)] at y
  unfold L
  linarith only [hs,eq,cost,y,G.meet,w,c,mul_le_mul_of_nonneg_left cv hk]

#print axioms Stop.path
#print axioms Stop.radical
#print axioms Stop.project
end Piercing.Prune

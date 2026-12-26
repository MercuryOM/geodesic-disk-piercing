import SpotGap
import Scene
import OpenOne
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Simplified
open Piercing.Right
variable {P : Set Plane} {o m v j a b u e q : Plane} {F : Plane → Plane} {f : ℝ → Plane}
  {σ B ρ k r s t h R D l x y V W H S C : ℝ}

theorem Frame.scene (fr : Frame P o m v j σ B ρ k)
    (kp : 0 < k) (kt : k < 1/3) (lo : 1 < R) (hi : R < 4) (dp : 1 ≤ D)
    (ds : D=max 1 (0.44*R) ∨
      (0.13 ≤ k ∧ ((D=100/87 ∧ R ≤ 3.2) ∨ (D=4/3 ∧ 3.2 ≤ R)))) :
    Scene R (Right.X m j) (Right.Y m σ j) (Right.X m v) (Right.Y m σ v) ⟪v,j⟫ D := by
  have w : 7/9 ≤ Right.X m v := by rw [fr.east];nlinarith
  have h : Right.Y m σ v ≤ 0 := by rw [fr.south];exact neg_nonpos.mpr (by positivity)
  have axis := unit_xy fr.hm fr.sign fr.hv
  have p0 := fr.side
  rw [Right.det fr.hm] at p0
  refine ⟨lo,hi,fr.cp,unit_xy fr.hm fr.sign fr.hj,w,by nlinarith only [w,axis],h,axis,
    Right.dot fr.hm fr.sign _ _,p0,dp,?_⟩
  rcases ds with l|⟨q,l⟩
  · exact Or.inl l
  have e : Right.X m v ≤ 9831/10169 := by rw [fr.east];nlinarith
  exact Or.inr ⟨l,e,by nlinarith only [w,h,e,axis]⟩

def NumericChapter := ∀ {R C S W H V D : ℝ}, Scene R C S W H V D → Found R C S W H V D

theorem from_numeric (num : NumericChapter) : LocalChapter := by
  intro ι _ P c r o ρ B F u v w s kp kt hb hc size
  obtain ⟨m,v',σ,j,ax,fr⟩ := choose_frame s kt hb hc
  let R := B/ρ
  have p := s.minimum.positive
  have sc : R*ρ=B := div_mul_cancel₀ _ p.ne'
  have lo : 1 < R := (one_lt_div p).mpr s.clearance.strict
  have hi : R < 4 := (div_lt_iff₀ p).mpr hb
  have ready (D : ℝ) (dp : 1 ≤ D)
      (ds : D=max 1 (0.44*R) ∨ (0.13 ≤ gapK u v ∧ ((D=100/87 ∧ R ≤ 3.2) ∨ (D=4/3 ∧ 3.2 ≤ R))))
      (near : ∀ i, target P c r o F u v i → D*ρ ≤ r i) : GapPoint P c r o F u v := by
    obtain ⟨d,l,x,y,dl,dh,dr,z⟩ := num (fr.scene kp kt lo hi dp ds)
    exact spot_gap s ax fr z kp kt sc dl ((mul_le_mul_of_nonneg_right dr p.le).trans_eq sc)
      (fun i h => (mul_le_mul_of_nonneg_right dh p.le).trans (near i h))
  rcases lt_or_ge (gapK u v) 0.13 with a|a
  · apply ready (max 1 (0.44*R)) (le_max_left _ _) (Or.inl rfl)
    intro i h
    rw [max_mul_of_nonneg _ _ p.le,one_mul,mul_assoc,sc]
    exact (size i h).1 a
  rcases le_total R 3.2 with h|h
  · exact ready (100/87) (by norm_num) (Or.inr ⟨a,Or.inl ⟨rfl,h⟩⟩)
      (fun i g => ((size i g).2 a).1)
  exact ready (4/3) (by norm_num) (Or.inr ⟨a,Or.inr ⟨rfl,h⟩⟩)
    (fun i g => ((size i g).2 a).2 ((mul_le_mul_of_nonneg_right h p.le).trans_eq sc))

#print axioms from_numeric
end Piercing.Simplified

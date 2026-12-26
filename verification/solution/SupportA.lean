import Routes
import Chart
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Piercing.Simplified
variable {ι : Type} {P : Set Plane} {c : ι → Plane} {r : ι → ℝ}
  {o u v w e : Plane} {ρ B H T : ℝ} {F : Plane → Plane} {j : ι}

theorem negative (s : Supported P c r o ρ B F u v w) {n : Plane} (hn : n ≠ 0) :
    ∃ a ∈ activeSet P c r o ρ F, ⟪n,a⟫ < 0 := by
  rcases s.surrounds.negative hn with h|h|h
  · exact ⟨u,s.first,h⟩
  · exact ⟨v,s.second,h⟩
  exact ⟨w,s.third,h⟩

theorem supports_A (s : Supported P c r o ρ B F u v w)
    (he : ‖e‖ = 1) (dir : F (c j) = d P o (c j) • e)
    (hd : 0 < d P o (c j)) (upper : rate P o (c j) (r j) ρ ≤ H)
    (hH : 0 ≤ H) (ht : H < 1) (hT : 0 ≤ T) (sq : T^2 ≤ 1-H^2) :
    ∃ C : Chart, C.ρ = ρ ∧ C.e = e ∧
    ∃ a ∈ activeSet P c r o ρ F, ∃ b ∈ activeSet P c r o ρ F,
      -H ≤ C.Xc a ∧ C.Xc a ≤ 0 ∧ C.Yc a ≤ -T ∧
      -H ≤ C.Xc b ∧ C.Xc b ≤ H ∧ T ≤ C.Yc b := by
  have lower (x : Plane) (hx : x ∈ activeSet P c r o ρ F) : -H ≤ ⟪x,e⟫ := by
    obtain ⟨i,hi⟩ := hx
    have h := s.minimum.support_bound s.radial hi.2.1 hi.2.2 hi.1 j
    rw [dir,real_inner_smul_right] at h
    apply le_of_mul_le_mul_left _ hd
    linarith only [h,(div_le_iff₀ hd).mp upper]
  obtain ⟨a,ha,ax⟩ := negative s (n := e) (norm_ne_zero_iff.mp (by rw [he];norm_num))
  rw [real_inner_comm a e] at ax
  obtain ⟨σ,hs,sy⟩ : ∃ σ : ℝ, σ^2=1 ∧ σ*det2 e a ≤ 0 := by
    rcases le_total (det2 e a) 0 with h|h
    · exact ⟨1,by norm_num,by simpa⟩
    exact ⟨-1,by norm_num,by simpa⟩
  let C : Chart := ⟨e,he,σ,hs,ρ,s.minimum.positive⟩
  have D := s.minimum.directions s.radial
  have ay : C.Yc a ≤ -T := by
    have h := C.norm a
    rw [D.units a ha] at h
    have q : C.Yc a ≤ 0 := sy
    have lo : -H ≤ C.Xc a := lower a ha
    have hi : C.Xc a < 0 := ax
    nlinarith only [q,h,sq,hT,lo,hi,hH]
  let S := Real.sqrt (1-H^2)
  have sp : 0 < S := Real.sqrt_pos.mpr (by nlinarith)
  have seq : S^2 = 1-H^2 := Real.sq_sqrt (by nlinarith)
  have st : T ≤ S := by nlinarith
  have ne : C.chart S (-H) ≠ 0 := by
    intro h
    have t := (C.coord S (-H)).1
    rw [h,Chart.Xc,inner_zero_left] at t
    exact sp.ne t
  obtain ⟨b,hb,bxy⟩ := negative s ne
  rw [C.dot,(C.coord _ _).1,(C.coord _ _).2] at bxy
  have unit := C.norm b
  rw [D.units b hb] at unit
  obtain ⟨xx,yy⟩ := cap_scalar (x:=C.Xc b) (y:= -C.Yc b) hH one_pos sp seq
    (by linarith only [unit]) (lower b hb) (by linarith only [bxy])
  exact ⟨C,rfl,rfl,a,ha,b,hb,lower a ha,ax.le,ay,lower b hb,
    (abs_le.mp xx).2,by linarith only [st,yy]⟩

#print axioms supports_A
end Piercing.Simplified

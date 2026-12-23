import RightNear
open Set Metric
open scoped RealInnerProductSpace
namespace Piercing.Right
open Prune (Limit Between)
variable {P : Set Plane} {o a b u v m n j e p q : Plane} {F M : Plane → Plane}
    {f : ℝ → Plane} {ρ B r s l t c R C S σ : ℝ}
variable {ι : Type} {A : ι → Plane} {radii : ι → ℝ}
  {w x y : Plane} {i k z : ι} {h L U V W : ℝ}
variable {g : Plane} {i' : ι}

set_option maxHeartbeats 2400000 in
theorem counter (last : Last P A radii o ρ B F u w x i y k a h j R C S)
    (pair : Pair u w m v σ) (d0 : Frame m v j σ C S) (p : Shot m v j e n σ R C S l c U) :
    Counter R C S h l c U := by
  obtain ⟨z,g,mem,detne,fan,miss⟩ := select last pair d0 p
  have supp := last.hard.supported
  have mn := supp.minimum
  have hp := mn.positive
  obtain ⟨i',contact⟩ := (pair.active supp).2
  obtain ⟨f,G⟩ := contact.target_sweep mn supp.radial mem.1 mem.2.1 mem.2.2.1
  have bound := mn.bound z
  rw [d_symm] at bound
  have lp := mul_pos p.len hp
  have lb : l*ρ ≤ B := last.scale ▸ mul_le_mul_of_nonneg_right p.inside hp.le
  have ng : ρ/(l*ρ) ≤ ⟪n,e⟫ := by
    apply (div_le_iff₀ lp).mpr
    linarith only [congrArg (fun v => v*ρ) p.normal]
  have cost : B*⟪n+v,j⟫ ≤ 2*ρ := by
    rw [← last.scale];linarith only [mul_le_mul_of_nonneg_right p.budget hp.le]
  have vc := d0.below (e := e) (p.x.symm ▸ p.east) (p.y.symm ▸ p.north.le)
  have cap : c*(l*ρ) ≤ ρ := by linarith only [mul_le_mul_of_nonneg_right p.cap hp.le]
  intro Z T lower upper
  have top : Z*ρ*⟪e,j⟫ ≤ T*ρ := by
    rw [dot d0.axis d0.sign,p.x,p.y,d0.cos,d0.sin]
    linarith only [mul_le_mul_of_nonneg_right upper hp.le]
  obtain ⟨t,q,pass,eq,stop,alt⟩ := Prune.left_all G supp.clearance hp
    (hp.le.trans (mn.radii z)) bound contact.1 detne p.unitE fan d0.ray p.between
    (Prune.limit_of_last last) lp lb p.unitN.le ng cost mem.1 (vc.trans_eq p.x) cap
    (last.scale ▸ mul_le_mul_of_nonneg_right lower hp.le) top miss
  rcases alt with ⟨near,ang,fail⟩|⟨δ,α,_,ang,fail⟩
  · left
    rw [true_dir last mem near] at ang
    have norm := scale_ang hp ang
    have cv := d0.below (e := j) (d0.cos.symm ▸ d0.cp.le) (d0.sin.symm ▸ d0.sp)
    obtain ⟨k0,b0,path⟩ := stop.path G pass eq rfl contact.1 d0.ray d0.axis d0.sign
      (d0.cp.le.trans_eq d0.cos.symm) (d0.sp.trans_eq d0.sin.symm) cv
    change Prune.Path B (X m j) (Y m σ j) (X m g) (Y m σ g) _ _ _ _ _ at path
    rw [d0.cos,d0.sin,← last.scale] at path
    obtain ⟨sg,xx⟩ := near_rate last pair mem
    obtain ⟨V,vp,vn,vx,vy⟩ := coords d0 p mem.2.1 fan
    refine ⟨_,_,_,_,V,_,_,_,_,norm,(div_le_one hp).mpr bound,
      (div_le_iff₀ hp).mpr (near.trans_eq last.scale.symm),sg,xx,vp,vn,vx,vy,scale_path hp path,?_⟩
    intro D test
    rw [← sub_div,div_lt_iff₀ hp]
    linarith only [fail _ (scale_test hp test)]
  right
  have nm := scale_ang hp ang
  rw [← last.scale,mul_div_cancel_right₀ _ hp.ne'] at nm
  refine ⟨⟨_,_,_,nm⟩,?_⟩
  intro D test
  exact lt_of_mul_lt_mul_right (last.scale.trans_lt (fail _ (scale_test hp test))) hp.le

#print axioms counter
end Piercing.Right


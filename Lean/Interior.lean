import Three
open Set Metric
namespace Piercing
open Inside Grid

theorem interior_complete : InteriorOpen := by
  intro ι _ P c R o ρ B F u v w j x s ref hB hh
  have m := s.minimum
  have hρ := m.positive
  let A : Room := ⟨P,o,ρ,F,m.region,m.origin,hρ,s.radial,
    (closedBall_subset_closedBall hB).trans s.clearance.inner⟩
  let I := {i | R i < d P o (c i)}
  have hI : Nonempty (↥I) := ⟨⟨j,ref.positive⟩⟩
  have hdir (i : ↥I) := m.direction s.radial (sub_pos.mpr i.property)
  choose dir hu he using hdir
  let z (i : ↥I) := (d P o (c i)-R i)/ρ
  have exc (i : ↥I) : d P o (c i)-R i = z i * ρ := (div_mul_cancel₀ _ hρ.ne').symm
  have bound (i : ↥I) : z i ≤ 1 := by
    apply (div_le_one hρ).mpr
    rw [d_symm]
    exact m.bound i
  have deep (i : ↥I) : 2.5*(1+z i)*ρ ≤ d P o (c i) := by
    have hratio := ref.min i i.property
    rw [Grid.ratio_eq,Grid.ratio_eq] at hratio
    have h' := hh.trans_le (le_of_mul_le_mul_left hratio Grid.base_pos)
    have hd : 0 < d P o (c i) := (hρ.trans_le (m.radii i)).trans i.property
    have ht := (lt_div_iff₀ hd).mp h'
    linarith only [ht,exc i]
  let T (i : ↥I) : Target A :=
    ⟨c i,R i,dir i,z i,m.centers i,hρ.le.trans (m.radii i),hu i,he i,
      div_pos (sub_pos.mpr i.property) hρ,bound i,exc i,deep i⟩
  obtain ⟨p,l,k,r,hp,hit⟩ := three_sites T (fun i j => m.pairs i j)
  refine ⟨![o,Inside.site A p l,Inside.site A p k,Inside.site A p r],?_,?_⟩
  · intro i
    fin_cases i
    · exact m.origin
    · exact site_mem A hp l
    · exact site_mem A hp k
    · exact site_mem A hp r
  intro i
  rcases le_or_gt (d P o (c i)) (R i) with hi|hi
  · exact ⟨0,(disk_iff m.region (m.centers i) (hρ.le.trans (m.radii i))).mpr
      ⟨m.origin,(d_symm P (c i) o).trans_le hi⟩⟩
  rcases hit ⟨i,hi⟩ with a|a|a
  · exact ⟨1,a⟩
  · exact ⟨2,a⟩
  exact ⟨3,a⟩

theorem clearance_four {ι : Type} [Finite ι] {P : Set Plane} {c : ι → Plane}
    {R : ι → ℝ} {o : Plane} {ρ B : ℝ}
    (m : Minimum P c R o ρ) (h : Clearance P o ρ B) (hb : 4*ρ ≤ B) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 := by
  obtain ⟨_,F,u,v,w,s⟩ := m.supported
  have S : Supported P c R o ρ B F u v w := {s with clearance := h}
  obtain ⟨j,v',ref⟩ := pick_reference S
  rcases le_or_gt (hstar P o (c j) (R j) ρ) (3/5) with h'|h'
  · exact interior_small S ref hb h'
  exact interior_complete S ref hb h'

theorem exact_iff_gap : ExactFour ↔ GapOpen :=
  exact_iff_branches.trans ⟨And.right,fun g => ⟨interior_complete,g⟩⟩

#print axioms Inside.test_both
#print axioms Inside.outer_test
#print axioms Inside.Target.basic
#print axioms Inside.Against.weak
#print axioms Inside.boost_inside
#print axioms Inside.Boost.segment
#print axioms Inside.Arc.strong
#print axioms Inside.Layout.pierce
#print axioms Inside.three_sites
#print axioms interior_complete
#print axioms clearance_four
#print axioms exact_iff_gap
end Piercing


import BookL0
import BookL1
import BookL2
import BookL3
import BookL4
import BookL5
import BookL6
import LNumbers
namespace Piercing.Simplified

theorem validL0 : LRow bookL0 := by
  refine ⟨edgesL0,raysL0,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL0,rowL0,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem validL1 : LRow bookL1 := by
  refine ⟨edgesL1,raysL1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL1,rowL1,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem validL2 : LRow bookL2 := by
  refine ⟨edgesL2,raysL2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL2,rowL2,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem validL3 : LRow bookL3 := by
  refine ⟨edgesL3,raysL3,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL3,rowL3,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem validL4 : LRow bookL4 := by
  refine ⟨edgesL4,raysL4,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL4,rowL4,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem validL5 : LRow bookL5 := by
  refine ⟨edgesL5,raysL5,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL5,rowL5,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem validL6 : LRow bookL6 := by
  refine ⟨edgesL6,raysL6,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals norm_num [Layout.b0,bookL6,rowL6,Fin.forall_fin_succ,Arc.root_pos,Arc.root_sq]

theorem choose_L {h : ℝ} (hp : 0 < h) (ht : h < 19/44) :
    ∃ R : Layout, LRow R ∧ R.R.L ≤ h ∧ h ≤ R.R.H := by
  rcases le_or_gt h 0.11 with p|q0
  · exact ⟨bookL0,validL0,by norm_num [bookL0,rowL0];linarith,by norm_num [bookL0,rowL0];linarith⟩
  rcases le_or_gt h 0.20 with p|q1
  · exact ⟨bookL1,validL1,by norm_num [bookL1,rowL1];linarith,by norm_num [bookL1,rowL1];linarith⟩
  rcases le_or_gt h 0.27 with p|q2
  · exact ⟨bookL2,validL2,by norm_num [bookL2,rowL2];linarith,by norm_num [bookL2,rowL2];linarith⟩
  rcases le_or_gt h 0.31 with p|q3
  · exact ⟨bookL3,validL3,by norm_num [bookL3,rowL3];linarith,by norm_num [bookL3,rowL3];linarith⟩
  rcases le_or_gt h 0.36 with p|q4
  · exact ⟨bookL4,validL4,by norm_num [bookL4,rowL4];linarith,by norm_num [bookL4,rowL4];linarith⟩
  rcases le_or_gt h 0.42 with p|q5
  · exact ⟨bookL5,validL5,by norm_num [bookL5,rowL5];linarith,by norm_num [bookL5,rowL5];linarith⟩
  exact ⟨bookL6,validL6,by norm_num [bookL6,rowL6];linarith,by norm_num [bookL6,rowL6];linarith⟩
#print axioms choose_L
end Piercing.Simplified

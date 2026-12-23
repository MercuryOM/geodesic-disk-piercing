import ApplyGrid
import Table0
import Table1
import Table2
import Table3
import Table4
import Table5
import Table6
namespace Piercing.Grid

def Covers (k h : ℤ) :=
  ∀ q : ℝ, 0 ≤ q → q ≤ h → ∃ (r : Row) (bs : List Box),
    certified r bs = true ∧ r.K ≤ k ∧ (r.L:ℝ) ≤ q ∧ q ≤ r.U

theorem initial {k h : ℤ} {r : Row} {bs : List Box} (hc : certified r bs = true)
    (e : r.L = 0 ∧ r.K ≤ k ∧ h ≤ r.U) : Covers k h := by
  intro q lo hi
  exact ⟨r,bs,hc,e.2.1,by simpa [e.1] using lo,hi.trans (by exact_mod_cast e.2.2)⟩

theorem appendRow {k h k' h' : ℤ} {r : Row} {bs : List Box}
    (old : Covers k h) (hc : certified r bs = true)
    (e : k ≤ k' ∧ r.L ≤ h ∧ r.K ≤ k' ∧ h' ≤ r.U) : Covers k' h' := by
  intro q lo hi
  rcases le_total q (h:ℝ) with hq|hq
  · obtain ⟨r',bs',a,b,d,f⟩ := old q lo hq
    exact ⟨r',bs',a,b.trans e.1,d,f⟩
  exact ⟨r,bs,hc,e.2.2.1,le_trans (by exact_mod_cast e.2.1) hq,hi.trans (by exact_mod_cast e.2.2.2)⟩

theorem upto0 : Covers 4000000000000 200000000000 :=
  initial checked0 (by decide +kernel)
theorem upto1 : Covers 4000000000000 300000000000 :=
  appendRow upto0 checked1 (by decide +kernel)
theorem upto2 : Covers 4000000000000 330000000000 :=
  appendRow upto1 checked2 (by decide +kernel)
theorem upto3 : Covers 4000000000000 345000000000 :=
  appendRow upto2 checked3 (by decide +kernel)
theorem upto4 : Covers 4000000000000 360000000000 :=
  appendRow upto3 checked4 (by decide +kernel)
theorem upto5 : Covers 4000000000000 375000000000 :=
  appendRow upto4 checked5 (by decide +kernel)
theorem upto6 : Covers 4000000000000 390000000000 :=
  appendRow upto5 checked6 (by decide +kernel)
theorem upto7 : Covers 4000000000000 397500000000 :=
  appendRow upto6 checked7 (by decide +kernel)
theorem upto8 : Covers 4000000000000 405000000000 :=
  appendRow upto7 checked8 (by decide +kernel)
theorem upto9 : Covers 4000000000000 420000000000 :=
  appendRow upto8 checked9 (by decide +kernel)
theorem upto10 : Covers 4000000000000 450000000000 :=
  appendRow upto9 checked10 (by decide +kernel)
theorem upto11 : Covers 4000000000000 500000000000 :=
  appendRow upto10 checked11 (by decide +kernel)
theorem upto12 : Covers 4000000000000 570000000000 :=
  appendRow upto11 checked12 (by decide +kernel)
theorem upto13 : Covers 4000000000000 600000000000 :=
  appendRow upto12 checked13 (by decide +kernel)
theorem upto14 : Covers 2900000000000 160000000000 :=
  initial checked14 (by decide +kernel)
theorem upto15 : Covers 3000000000000 205000000000 :=
  appendRow upto14 checked15 (by decide +kernel)
theorem upto16 : Covers 3200000000000 250000000000 :=
  appendRow upto15 checked16 (by decide +kernel)
theorem upto17 : Covers 3400000000000 300000000000 :=
  appendRow upto16 checked17 (by decide +kernel)
theorem upto18 : Covers 3700000000000 310000000000 :=
  appendRow upto17 checked18 (by decide +kernel)
theorem upto19 : Covers 3700000000000 320000000000 :=
  appendRow upto18 checked19 (by decide +kernel)
theorem upto20 : Covers 3700000000000 340000000000 :=
  appendRow upto19 checked20 (by decide +kernel)

variable {ι : Type} {P : Set Plane} {c : ι → Plane} {R : ι → ℝ} {o : Plane}
    {ρ B : ℝ} {F : Plane → Plane} {j : ι} {v U V W : Plane}

theorem use_table {k h : ℤ} (table : Covers k h)
    (s : Supported P c R o ρ B F U V W) (ref : Reference P c R o ρ F j v)
    (hk : (k:ℝ)*ρ ≤ M*B) (hh : ratio P o (c j) (R j) ρ ≤ h) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 := by
  obtain ⟨r,bs,hc,he,hl,hu⟩ := table _ (ratio_bounds s.minimum ref).1 hh
  have hp := s.minimum.positive
  apply pierce_row s ref hc (div_pos base_pos hp) (div_mul_cancel₀ _ hp.ne') _ hl hu
  rw [div_mul_eq_mul_div]
  exact le_trans (by exact_mod_cast he : (r.K:ℝ) ≤ k) ((le_div_iff₀ hp).mpr hk)

noncomputable def hstar (P : Set Plane) (o c : Plane) (R ρ : ℝ) := (R-ρ)/d P o c

theorem ratio_eq (P : Set Plane) (o c : Plane) (R ρ : ℝ) :
    ratio P o c R ρ = M*hstar P o c R ρ := by unfold ratio hstar;ring

def InTable (ρ B h : ℝ) :=
  (4*ρ ≤ B ∧ h ≤ 3/5) ∨
  (2.9*ρ ≤ B ∧ h ≤ 0.16) ∨ (3*ρ ≤ B ∧ h ≤ 0.205) ∨
  (3.2*ρ ≤ B ∧ h ≤ 0.25) ∨ (3.4*ρ ≤ B ∧ h ≤ 0.30) ∨ (3.7*ρ ≤ B ∧ h ≤ 0.34)

set_option maxHeartbeats 1000000 in
theorem table_pierces (s : Supported P c R o ρ B F U V W) (ref : Reference P c R o ρ F j v)
    (h : InTable ρ B (hstar P o (c j) (R j) ρ)) :
    Pierces (fun i => geoDisk P (c i) (R i)) P 4 := by
  rcases h with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · apply use_table upto13 s ref
    · norm_num [M,base]; linarith only [a]
    rw [ratio_eq]
    norm_num [M,base]
    linarith only [b]
  · apply use_table upto14 s ref
    · norm_num [M,base]; linarith only [a]
    rw [ratio_eq]
    norm_num [M,base]
    linarith only [b]
  · apply use_table upto15 s ref
    · norm_num [M,base]; linarith only [a]
    rw [ratio_eq]
    norm_num [M,base]
    linarith only [b]
  · apply use_table upto16 s ref
    · norm_num [M,base]; linarith only [a]
    rw [ratio_eq]
    norm_num [M,base]
    linarith only [b]
  · apply use_table upto17 s ref
    · norm_num [M,base]; linarith only [a]
    rw [ratio_eq]
    norm_num [M,base]
    linarith only [b]
  · apply use_table upto20 s ref
    · norm_num [M,base]; linarith only [a]
    rw [ratio_eq]
    norm_num [M,base]
    linarith only [b]

#print axioms use_table
#print axioms table_pierces
end Piercing.Grid

import Ranges
namespace Piercing
variable {k : ℝ}
theorem test025 (lo : 0.025 ≤ k) (hi : k < 1/3) : KTest k 1.01 :=
  KTest.range (a := 0.999687) (b := 0.999688) (c := 0.99276) (t := 0.120114) lo hi (by norm_num)

theorem test05 (lo : 0.05 ≤ k) (hi : k < 1/3) : KTest k 1.04 :=
  KTest.range (a := 0.998749) (b := 0.99875) (c := 0.97145) (t := 0.237244) lo hi (by norm_num)

theorem test075 (lo : 0.075 ≤ k) (hi : k < 1/3) : KTest k 1.1 :=
  KTest.range (a := 0.997183) (b := 0.997184) (c := 0.93734) (t := 0.348416) lo hi (by norm_num)

theorem test1 (lo : 0.1 ≤ k) (hi : k < 1/3) : KTest k 1.18 :=
  KTest.range (a := 0.994987) (b := 0.994988) (c := 0.89233) (t := 0.451383) lo hi (by norm_num)

theorem test13 (lo : 0.13 ≤ k) (hi : k < 1/3) : KTest k 1.33 :=
  KTest.range (a := 0.991513) (b := 0.991514) (c := 0.82718) (t := 0.561937) lo hi (by norm_num)

theorem test15 (lo : 0.15 ≤ k) (hi : k < 1/3) : KTest k 1.47 :=
  KTest.range (a := 0.988685) (b := 0.988686) (c := 0.77896) (t := 0.627073) lo hi (by norm_num)

theorem test18 (lo : 0.18 ≤ k) (hi : k < 1/3) : KTest k 1.77 :=
  KTest.range (a := 0.983666) (b := 0.983667) (c := 0.70244) (t := 0.711742) lo hi (by norm_num)

theorem test2 (lo : 0.2 ≤ k) (hi : k < 1/3) : KTest k 2.06 :=
  KTest.range (a := 0.979795) (b := 0.979796) (c := 0.65023) (t := 0.759737) lo hi (by norm_num)

theorem test22 (lo : 0.22 ≤ k) (hi : k < 1/3) : KTest k 2.45 :=
  KTest.range (a := 0.975499) (b := 0.9755) (c := 0.59813) (t := 0.801399) lo hi (by norm_num)

theorem test23 (lo : 0.23 ≤ k) (hi : k < 1/3) : KTest k 2.7 :=
  KTest.range (a := 0.97319) (b := 0.973191) (c := 0.57236) (t := 0.820002) lo hi (by norm_num)

theorem test237 (lo : 0.237 ≤ k) (hi : k < 1/3) : KTest k 2.9 :=
  KTest.range (a := 0.971509) (b := 0.97151) (c := 0.5545) (t := 0.832183) lo hi (by norm_num)

theorem test24 (lo : 0.24 ≤ k) (hi : k < 1/3) : KTest k 3 :=
  KTest.range (a := 0.970772) (b := 0.970773) (c := 0.54689) (t := 0.837204) lo hi (by norm_num)

theorem test245 (lo : 0.245 ≤ k) (hi : k < 1/3) : KTest k 3.2 :=
  KTest.range (a := 0.969523) (b := 0.969524) (c := 0.53429) (t := 0.845301) lo hi (by norm_num)

theorem test25 (lo : 0.25 ≤ k) (hi : k < 1/3) : KTest k 3.4 :=
  KTest.range (a := 0.968245) (b := 0.968246) (c := 0.52179) (t := 0.853073) lo hi (by norm_num)

theorem test256 (lo : 0.256 ≤ k) (hi : k < 1/3) : KTest k 3.7 :=
  KTest.range (a := 0.966676) (b := 0.966677) (c := 0.50693) (t := 0.861987) lo hi (by norm_num)

theorem test25882 (lo : 0.25882 ≤ k) (hi : k < 1/3) : KTest k 3.86 :=
  KTest.range (a := 0.965925) (b := 0.965926) (c := 0.5) (t := 0.866025) lo hi (by norm_num)

theorem test269 (lo : 0.269 ≤ k) (hi : k < 1/3) : KTest k 4 :=
  KTest.range (a := 0.96314) (b := 0.963141) (c := 0.5) (t := 0.866025) lo hi (by norm_num)


#print axioms KTest.range
#print axioms test25
#print axioms test25882
end Piercing

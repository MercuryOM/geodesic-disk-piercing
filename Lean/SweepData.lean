import Repair
namespace Piercing.Mid

def quad (c m ε u : ℝ) := (1-m^2)*(1-u^2) - (1+2*c*ε-(2*c+m)*u)^2

structure Test (l r H c t m p a ε b : ℝ) : Prop where
  width : 1/3 ≤ c
  top : c < 1
  sine : 0 ≤ t
  root : t^2 ≤ 1-c^2
  hi : 0 < r
  reach : r*(c*0.991514-t*0.13) < 1
  wing : m ≤ 2*0.13*0.991513*t-c*(1-2*0.13^2)
  mn : -1 < m
  neg : m ≤ 0
  both : m ≤ c
  start : 0 < a
  slope : (1-c)*p ≤ c*(1+m)
  base : a ≤ m+p
  steep : c < p
  size : 1 ≤ c*l
  far : 1 ≤ 2*c*a*l
  err : 0 ≤ ε
  shift : c ≤ a ∨ (c-a)^2 ≤ 4*(p-c)*ε
  upper : 1 ≤ 2*c*(b-ε)+H
  left : 0 ≤ quad c m ε a
  right : 0 ≤ quad c m ε b

def Row (l r H : ℝ) := ∃ c t m p a ε b, Test l r H c t m p a ε b

theorem row0 : Row 1.33 1.5 0.13 := by
  refine ⟨0.7579,0.65237,-0.56411,1.36456,0.80044,0.000001,0.573956,?_⟩
  constructor <;> norm_num [quad]

theorem row1 : Row 1.5 1.75 0.13 := by
  refine ⟨0.67326,0.739405,-0.4599,1.11289,0.65298,0.000234,0.646344,?_⟩
  constructor <;> norm_num [quad]

theorem row2 : Row 1.75 2.15 0.13 := by
  refine ⟨0.57625,0.817273,-0.34609,0.88924,0.54314,0.000876,0.755757,?_⟩
  constructor <;> norm_num [quad]

theorem row3 : Row 2.15 2.6 0.13 := by
  refine ⟨0.50135,0.865244,-0.26136,0.74263,0.48126,0.000419,0.868077,?_⟩
  constructor <;> norm_num [quad]

theorem row4 : Row 2.6 2.9 0.13 := by
  refine ⟨0.46392,0.885877,-0.21987,0.67511,0.45523,0.000090,0.937752,?_⟩
  constructor <;> norm_num [quad]

theorem row5 : Row 2.9 3 0.16 := by
  refine ⟨0.45306,0.89148,-0.20793,0.65611,0.44817,0.000030,0.92706,?_⟩
  constructor <;> norm_num [quad]

theorem row6 : Row 3 3.2 0.205 := by
  refine ⟨0.43333,0.901235,-0.18636,0.62218,0.43581,0.000001,0.917316,?_⟩
  constructor <;> norm_num [quad]

theorem row7 : Row 3.2 3.4 0.25 := by
  refine ⟨0.41587,0.909424,-0.16738,0.59278,0.42539,0.000001,0.901726,?_⟩
  constructor <;> norm_num [quad]

theorem row8 : Row 3.4 3.7 0.3 := by
  refine ⟨0.39313,0.919482,-0.14281,0.55528,0.41246,0.000001,0.8902920000000001,?_⟩
  constructor <;> norm_num [quad]

theorem row9 : Row 3.7 4 0.34 := by
  refine ⟨0.37375,0.927529,-0.12201,0.52399,0.40197,0.000001,0.882945,?_⟩
  constructor <;> norm_num [quad]

end Piercing.Mid

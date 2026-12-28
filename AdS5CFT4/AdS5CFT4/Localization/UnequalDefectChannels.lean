import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
/-! # The literal three R-polynomial channels for unequal charges 2,3
Independent coordinates s=√z,t=√zbar, so r=st and z+zbar=s²+t².
All coefficients below are divided by √(3λ)/N². Source (5.27--29).
These are the selected leading strong/large-rank connected channels,
including the subleading disconnected one-point-product constant. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.UnequalDefect

def f0 (r d:ℝ):ℝ:= -r^2*(1+4*r+r^2)/(2*d*(1+r)^4)
def f1 (r d:ℝ):ℝ:= 3*r^2/(d*(1+r)^2)+r*(3*r^2+2*r+3)/(4*(1+r)^4)
def f2 (r l:ℝ):ℝ:= -(11/32)+r*(l-3*r^2-4*r-3)/(4*(1+r)^4)
def sig (a:ℝ):ℝ:= -(1-a)^2/(2*a)
def amp (r d l a:ℝ):ℝ:= f0 r d*sig a^2+f1 r d*sig a+f2 r l
def position (s t a:ℝ):ℝ:=amp (s*t) ((1-s^2)*(1-t^2)) (s^2+t^2) a

def a0 (r d l:ℝ):ℝ:=f2 r l+f1 r d+6/5*f0 r d
def a1 (r d:ℝ):ℝ:=f1 r d+2*f0 r d
def a2 (r d:ℝ):ℝ:=f0 r d
def h1 (σ:ℝ):ℝ:=σ-1
def h2 (σ:ℝ):ℝ:=σ^2-2*σ+4/5
/-- These are exactly the degree-zero, -one and -two terminating
R-symmetry blocks of (5.9). -/
theorem R_basis (r d l a:ℝ):
    amp r d l a=a0 r d l+a1 r d*h1 (sig a)+a2 r d*h2 (sig a):=by
  unfold amp a0 a1 a2 h1 h2
  ring

theorem exchange (s t a:ℝ):position s t a=position t s a:=by
  unfold position
  rw [mul_comm s t,mul_comm (1-s^2) (1-t^2),add_comm (s^2) (t^2)]

theorem inverse_channels {r d l:ℝ}(R:r≠0)(D:d≠0)(U:1+r≠0):
  f0 r⁻¹ (d/r^2)=f0 r d ∧
  f1 r⁻¹ (d/r^2)=f1 r d ∧
  f2 r⁻¹ (l/r^2)=f2 r l :=by
  have V:1+r⁻¹=(1+r)/r:=by field_simp [R];ring
  constructor
  · unfold f0;rw [V];field_simp [R,D,U];ring
  · constructor
    · unfold f1;rw [V];field_simp [R,D,U];ring
    · unfold f2;rw [V];field_simp [R,U];ring

theorem inversion {s t a:ℝ}(S:s≠0)(T:t≠0)(D:(1-s^2)*(1-t^2)≠0)(U:1+s*t≠0):
    position s⁻¹ t⁻¹ a=position s t a:=by
  have R: s*t≠0:=mul_ne_zero S T
  have E: s⁻¹*t⁻¹=(s*t)⁻¹:=by ring
  have F:(1-(s⁻¹)^2)*(1-(t⁻¹)^2)=(1-s^2)*(1-t^2)/(s*t)^2:=by
    field_simp [S,T];ring
  have G:(s⁻¹)^2+(t⁻¹)^2=(s^2+t^2)/(s*t)^2:=by field_simp [S,T];ring
  unfold position amp
  rw [E,F,G]
  obtain ⟨P,Q,V⟩:=inverse_channels R D U (l:=s^2+t^2)
  rw [P,Q,V]

#print axioms R_basis
#print axioms inversion
end AdS5CFT4.Localization.UnequalDefect

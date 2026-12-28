import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Independent geometric area/charges of the regular two-spin AdS₅ BPS black hole
Start from CCLP, hep-th/0506029, (2),(8)–(14),(20),(22), before taking the
BPS limit. The CFT orientation is Q_I=Q_Maxwell/√3, compatible with
E−J_a−J_b−3Q_I=0, L=1. The angular area of the degenerating horizon is
integrated, not inferred from the entropy functional. The three incoming
R charges coincide here; the two rotations need not. -/
open Real MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.IndexHorizon
def Xi (a:ℝ):=1-a^2
def q0(a b:ℝ):=(a+b)*(1+a)*(1+b)
def m0(a b:ℝ):=q0 a b*(1+a+b)
def rad2(a b:ℝ):=a+b+a*b
/-- x=r², and original radial numerator x Δ_r. -/
def radial(a b q m x:ℝ):=(x+a^2)*(x+b^2)*(1+x)+q^2+2*a*b*q-2*m*x
theorem double_root(a b x:ℝ):
    radial a b (q0 a b) (m0 a b) x=(x-rad2 a b)^2*(x+(1+a+b)^2):=by
  simp [radial,q0,m0,rad2];ring
theorem exterior {a b x:ℝ}(A:0<a)(B:0<b)(H:rad2 a b<x):
    0<radial a b (q0 a b) (m0 a b) x:=by
  rw [double_root];apply mul_pos (sq_pos_of_pos (sub_pos.mpr H))
  have R:0<rad2 a b:=by dsimp [rad2];positivity
  exact add_pos_of_pos_of_nonneg (lt_trans R H) (sq_nonneg _)
def tempNum(a b q x:ℝ):=x^2*(1+2*x+a^2+b^2)-(a*b+q)^2
theorem extremal(a b:ℝ):tempNum a b (q0 a b) (rad2 a b)=0:=by simp [tempNum,q0,rad2];ring
def qphys(A a b:ℝ):=A*q0 a b/(Xi a*Xi b)
def jphys(A a b:ℝ):=A*(2*a*m0 a b+q0 a b*b*(1+a^2))/(Xi a^2*Xi b)
def ephys(A a b:ℝ):=A*(m0 a b*(2*Xi a+2*Xi b-Xi a*Xi b)+2*q0 a b*a*b*(Xi a+Xi b))/(Xi a^2*Xi b^2)
def areaOver4G(A a b r:ℝ):=2*π*A*((r^2+a^2)*(r^2+b^2)+a*b*q0 a b)/(Xi a*Xi b*r)
def unitQ(a b:ℝ):=(a+b)/((1-a)*(1-b))
def unitJ(a b:ℝ):=(a+b)*(2*a+b+a*b)/((1-a)^2*(1-b))
theorem factors {a b:ℝ}(A:0<a)(B:0<b)(U:a<1)(V:b<1):Xi a≠0 ∧ Xi b≠0 ∧ 1-a≠0 ∧ 1-b≠0:=by
  unfold Xi;constructor
  · nlinarith [mul_pos (sub_pos.mpr U) (show 0<1+a by positivity)]
  constructor
  · nlinarith [mul_pos (sub_pos.mpr V) (show 0<1+b by positivity)]
  exact ⟨(sub_pos.mpr U).ne',(sub_pos.mpr V).ne'⟩
theorem canonical(A:ℝ){a b:ℝ}(ha:0<a)(hb:0<b)(ua:a<1)(ub:b<1):
    qphys A a b=A*unitQ a b ∧ jphys A a b=A*unitJ a b ∧
    ephys A a b=jphys A a b+jphys A b a+3*qphys A a b:=by
  obtain ⟨P,Q,R,S⟩:=factors ha hb ua ub
  constructor
  · unfold qphys unitQ;field_simp [P,Q,R,S];simp [Xi,q0];ring
  constructor
  · unfold jphys unitJ;field_simp [P,Q,R,S];simp [Xi,q0,m0];ring
  · unfold ephys jphys qphys;field_simp [P,Q];simp [Xi,q0,m0];ring_nf <;>simp
theorem sq_det {a b r θ:ℝ}(M:r^2=rad2 a b):
    (unitQ a b*r*cos θ*sin θ)^2=(a+b)^2*rad2 a b*sin (2*θ)^2/(4*(1-a)^2*(1-b)^2):=by
  rw [Real.sin_two_mul,←M]
  by_cases A:1-a=0
  · simp [unitQ,A]
  by_cases B:1-b=0
  · simp [unitQ,B]
  unfold unitQ;field_simp [A,B];ring
theorem angular {a b r:ℝ}(ha:0<a)(hb:0<b)(ua:a<1)(ub:b<1)(rr:0<r):
    (2*π)^2*(∫θ in (0:ℝ)..π/2,|unitQ a b*r*cos θ*sin θ|)=2*π^2*unitQ a b*r:=by
  have p:0<unitQ a b:=div_pos (add_pos ha hb) (mul_pos (sub_pos.mpr ua) (sub_pos.mpr ub))
  have Z:0≤π/2:=by positivity
  have R: (∫θ in (0:ℝ)..π/2,|unitQ a b*r*cos θ*sin θ|)=
      ∫θ in (0:ℝ)..π/2,(unitQ a b*r/2)*sin (2*θ):=by
    apply intervalIntegral.integral_congr;intro θ H;rw [Set.uIcc_of_le Z] at H;dsimp only
    rw [abs_of_nonneg (by have := Real.cos_nonneg_of_mem_Icc (show θ∈Set.Icc (-(π/2)) (π/2) from ⟨by linarith [H.1],H.2⟩);have:=Real.sin_nonneg_of_mem_Icc (show θ∈Set.Icc 0 π from ⟨H.1,by linarith [H.2,pi_pos]⟩);positivity),Real.sin_two_mul];ring
  rw [R,intervalIntegral.integral_const_mul]
  have I: (∫θ in (0:ℝ)..π/2,sin (2*θ))=1:=by
    rw [intervalIntegral.integral_comp_mul_left (f:=sin) (c:=2) (by norm_num)]
    rw [show (2:ℝ)*(π/2)=π by ring];norm_num [integral_sin]
  rw [I];ring
theorem entropy(A:ℝ){a b r:ℝ}(ha:0<a)(hb:0<b)(ua:a<1)(ub:b<1)(rr:0<r)(M:r^2=rad2 a b):
    areaOver4G A a b r=2*π*A*unitQ a b*r:=by
  obtain ⟨P,Q,R,S⟩:=factors ha hb ua ub
  have id:(r^2+a^2)*(r^2+b^2)+a*b*q0 a b=(1+a)*(1+b)*(a+b)*r^2:=by
    rw [M];simp [rad2,q0];ring
  unfold areaOver4G unitQ;rw [id];field_simp [P,Q,R,S,rr.ne'];simp [Xi];ring
theorem bps_entropy_square(A:ℝ){a b r:ℝ}(ha:0<a)(hb:0<b)(ua:a<1)(ub:b<1)(M:r^2=rad2 a b):
    (A*unitQ a b*r)^2=3*(qphys A a b)^2-A*(jphys A a b+jphys A b a):=by
  rw [(canonical A ha hb ua ub).1,(canonical A ha hb ua ub).2.1,(canonical A hb ha ub ua).2.1]
  have R:1-a≠0:=(sub_pos.mpr ua).ne';have S:1-b≠0:=(sub_pos.mpr ub).ne'
  rw [mul_pow,M];unfold unitQ unitJ rad2;field_simp [R,S];ring
theorem bps_constraint(A:ℝ){a b:ℝ}(ha:0<a)(hb:0<b)(ua:a<1)(ub:b<1):
    let Q:=qphys A a b;let J:=jphys A a b;let K:=jphys A b a
    (3*Q+A)*(3*Q^2-A*(J+K))=Q^3+A*J*K:=by
  dsimp only;rw [(canonical A ha hb ua ub).1,(canonical A ha hb ua ub).2.1,(canonical A hb ha ub ua).2.1]
  have R:1-a≠0:=(sub_pos.mpr ua).ne';have S:1-b≠0:=(sub_pos.mpr ub).ne'
  unfold unitQ unitJ;field_simp [R,S];ring
#print axioms canonical
#print axioms angular
#print axioms bps_entropy_square
#print axioms bps_constraint
end AdS5CFT4.SUSY.IndexHorizon

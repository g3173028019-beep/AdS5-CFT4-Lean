import AdS5CFT4.Perturbative.InclusiveBPSVirtualTriangle
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! # Physical real and virtual rate normalization at fixed timelike Q=q²

Inputs: arXiv:1410.8485 (5.2),(5.4),(5.5),(5.8), (E.2)-(E.5),
(B.1),(B.2) give the two-particle Born matrix element, both squared
matrix element coefficients and DR phase-space constants. Use a=-eps,
M=mu². The equivalent duplication-form two-body volume is
Q^a Γ(1+a)/[2 (4π)^(1+a) Γ(2+2a)]. The loop-coupling convention
g² = gYM² N/(4π)^(2+a) * exp(γ a) is retained explicitly.
The ratios are independently reduced; no assumed finite-rate cancellation.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.InclusiveBPS
open Real Filter
open scoped Topology

def phase2 (a Q : ℝ) := Q^a*Gamma (1+a)/(2*(4*π)^(1+a)*Gamma (2+2*a))
def phase3 (a Q : ℝ) := Q^(1+2*a)/(2*(4*π)^(3+2*a)*Gamma (2+2*a))
def couplingRatio (a : ℝ) := (4*π)^(2+a)*exp (-eulerMascheroniConstant*a)
def scale (a Q M : ℝ) := (Q/M)^a

def bornRate (N a Q : ℝ) := (N^2-1)/2*phase2 a Q
def realRate (a Q M : ℝ) :=
  (4/3)*couplingRatio a*M^(-a)/Q*(phase3 a Q/phase2 a Q)*realIntegral a
def virtualRate (a Q M : ℝ) :=
  -4*exp (-eulerMascheroniConstant*a)*M^(-a)*Q*triangle a Q*cos (π*a)

def realNorm (a : ℝ) :=
  exp (-eulerMascheroniConstant*a)*Gamma (1+a)^2/Gamma (1+3*a)
def virtNorm (a : ℝ) :=
  exp (-eulerMascheroniConstant*a)*Gamma (1-a)*Gamma (1+a)^2/Gamma (1+2*a)

theorem born_four (N Q : ℝ) : bornRate N 0 Q=(N^2-1)/(16*π) := by
  unfold bornRate phase2
  norm_num [Real.rpow_zero,Real.rpow_one,Real.Gamma_one,Real.Gamma_add_one]
  field_simp [Real.pi_ne_zero]
  ring

theorem phase_ratio {a Q : ℝ} (ha : 0<a) (hQ : 0<Q) :
    phase3 a Q/phase2 a Q = Q*Q^a/((4*π)^(2+a)*Gamma (1+a)) := by
  have P : 0<4*π := by positivity
  have G : 0<Gamma (1+a) := Gamma_pos_of_pos (by positivity)
  have H : 0<Gamma (2+2*a) := Gamma_pos_of_pos (by positivity)
  have X : Q^(1+2*a)=Q*Q^a*Q^a := by
    rw [show 1+2*a=1+a+a by ring,Real.rpow_add hQ,Real.rpow_add hQ,Real.rpow_one]
  have Y : (4*π)^(3+2*a)=(4*π)^(2+a)*(4*π)^(1+a) := by
    rw [←Real.rpow_add P]
    congr 1
    ring
  rw [phase2,phase3,X,Y]
  field_simp [G.ne',H.ne', (Real.rpow_pos_of_pos hQ a).ne',
    (Real.rpow_pos_of_pos P (2+a)).ne',(Real.rpow_pos_of_pos P (1+a)).ne']

theorem Gamma_recur {x : ℝ} (hx : 0<x) : Gamma x=Gamma (1+x)/x := by
  rw [add_comm 1 x,Gamma_add_one hx.ne']
  field_simp

theorem real_rate_exact {a Q M : ℝ} (ha : 0<a) (hQ : 0<Q) (hM : 0<M) :
    realRate a Q M=4/a^2*scale a Q M*realNorm a := by
  have P : 0<4*π := by positivity
  have H : Gamma (1+a)≠0 := (Gamma_pos_of_pos (by positivity)).ne'
  have H3 : Gamma (1+3*a)≠0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [realRate,phase_ratio ha hQ,real_phase_exact ha,Gamma_recur ha,
    Gamma_recur (by positivity : 0<3*a),couplingRatio,scale,Real.div_rpow hQ.le hM.le,
    Real.rpow_neg hM.le,realNorm]
  field_simp [H,H3,hQ.ne',ha.ne',(Real.rpow_pos_of_pos hM a).ne',
    (Real.rpow_pos_of_pos P (2+a)).ne'] <;> ring

theorem virtual_rate_exact {a Q M : ℝ} (ha : 0<a) (h1 : a<1) (hQ : 0<Q) (hM : 0<M) :
    virtualRate a Q M= -(4/a^2)*scale a Q M*virtNorm a*cos (π*a) := by
  have X : Q*Q^(a-1)=Q^a := by
    calc
      _ = Q^(1:ℝ)*Q^(a-1) := by rw [Real.rpow_one]
      _ = Q^(1+(a-1)) := (Real.rpow_add hQ _ _).symm
      _ = _ := by congr 1 <;>ring
  rw [virtualRate,virtual_triangle_exact ha h1 hQ,Gamma_recur ha,scale,Real.div_rpow hQ.le hM.le,
    Real.rpow_neg hM.le,virtNorm]
  -- Keep the scale cancellation in the actual positive Q branch.
  have E : Q^(a-1)=Q^a/Q := (Real.rpow_sub hQ _ _).trans (by rw [Real.rpow_one])
  rw [E]
  field_simp <;>ring

theorem timelike_phase (a : ℝ) : (Complex.exp ((π*a:ℝ)*Complex.I)).re=cos (π*a) := by
  rw [Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero]

#print axioms born_four
#print axioms real_rate_exact
#print axioms virtual_rate_exact
#print axioms timelike_phase
end AdS5CFT4.Perturbative.InclusiveBPS

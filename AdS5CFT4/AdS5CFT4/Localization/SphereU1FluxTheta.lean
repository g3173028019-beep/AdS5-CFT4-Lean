import AdS5CFT4.Localization.SphereU1HeatSpectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
/-! # Compact U(1) heat sectors and their exact dual flux theta sum
Poisson summation of the *literal* shifted integer character weights
gives the flux Fourier series. Its zero-flux factor is the genuine
projected Gaussian expression, while for negative coupling the
full compact flux partition weights fail even to tend to zero.
This demonstrates why one must not simply equate the full compact
2d YM heat partition with the 4d supersymmetric analytic
continuation. The standard heat-character gluing model is an input.
-/
open Real Set Filter Complex
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SphereU1FluxTheta
open SphereU1HeatSpectrum
def fluxTheta(t x:ℝ):ℂ:=∑'k:ℤ,Complex.exp (-π/(t:ℂ)*(k:ℂ)^2-2*π*I*(x:ℂ)*(k:ℂ))
def factor(t:ℝ):ℝ:=1/(1/t)^(1/2:ℝ)
theorem shifted_Poisson {t:ℝ}(T:0<t)(x:ℝ):
    fluxTheta t x=(factor t:ℂ)*(shiftedTheta t x:ℂ):=by
  have P:0<(1/t:ℝ):=by positivity
  have H:=Complex.tsum_exp_neg_quadratic (a:=((1/t:ℝ):ℂ)) (by simpa using P) (-I*(x:ℂ))
  have L(k:ℤ):Complex.exp (-π*((1/t:ℝ):ℂ)*(k:ℂ)^2+2*π*(-I*(x:ℂ))*k)=
    Complex.exp (-π/(t:ℂ)*(k:ℂ)^2-2*π*I*(x:ℂ)*k):=by
    congr 1
    push_cast
    ring
  have J:I*(-I*(x:ℂ))=(x:ℂ):=by
    ring_nf
    rw [Complex.I_sq]
    ring
  have R(k:ℤ):Complex.exp (-π/((1/t:ℝ):ℂ)*((k:ℂ)+I*(-I*(x:ℂ)))^2)=
      Complex.ofReal (Real.exp (-π*t*((k:ℝ)+x)^2)):=by
    rw [J,Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp [show (t:ℂ)≠0 by exact_mod_cast T.ne'] <;>ring
  simp_rw [L,R] at H
  rw [←Complex.ofReal_tsum] at H
  have CP:Complex.ofReal ((1/t)^(1/2:ℝ))=((1/t:ℝ):ℂ)^(1/2:ℂ):=by
    simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using Complex.ofReal_cpow P.le (1/2:ℝ)
  rw [←CP] at H
  unfold fluxTheta shiftedTheta factor
  rw [Complex.ofReal_div,Complex.ofReal_one]
  exact H
theorem factor_pos {t:ℝ}(T:0<t):0<factor t:=by unfold factor;positivity
theorem flux_zero_pos {g A B C:ℝ}(G:0<g)(A0:0<A)(B0:0<B)(C0:0<C):
    let t:=g*area A B C/(2*π)
    fluxTheta t 0≠0:=by
  let t:=g*area A B C/(2*π)
  have P:0<t:=by unfold t area;positivity
  have Z:0<shiftedTheta t 0:=by rw [←vacuum_shift A0 B0 C0];exact heat_positive G A0.le B0.le C0 0 0
  change fluxTheta t 0≠0
  rw [shifted_Poisson P]
  exact mul_ne_zero (by exact_mod_cast (factor_pos P).ne') (by exact_mod_cast Z.ne')
theorem full_flux_form {g A B C:ℝ}(G:0<g)(A0:0<A)(B0:0<B)(C0:0<C)(m n:ℤ):
    let t:=g*area A B C/(2*π)
    ((heatSum g A B C m n/heatSum g A B C 0 0:ℝ):ℂ)=
      (Real.exp (-(g/2)*fluct A B C m n):ℂ)*fluxTheta t (offset A B C m n)/fluxTheta t 0:=by
  let t:=g*area A B C/(2*π)
  have P:0<t:=by unfold t area;positivity
  have Z:0<shiftedTheta t 0:=by rw [←vacuum_shift A0 B0 C0];exact heat_positive G A0.le B0.le C0 0 0
  change _= _*fluxTheta t (offset A B C m n)/fluxTheta t 0
  rw [normalized G A0 B0 C0]
  change ((Real.exp (-(g/2)*fluct A B C m n)*shiftedTheta t (offset A B C m n)/shiftedTheta t 0:ℝ):ℂ)=
    (Real.exp (-(g/2)*fluct A B C m n):ℂ)*fluxTheta t (offset A B C m n)/fluxTheta t 0
  rw [shifted_Poisson P,shifted_Poisson P]
  push_cast
  field_simp [show (factor t:ℂ)≠0 by exact_mod_cast (factor_pos P).ne',
    show (shiftedTheta t 0:ℂ)≠0 by exact_mod_cast Z.ne'] <;>ring
theorem negative_flux_unsummable {g A:ℝ}(G:g<0)(A0:0<A):
    ¬Summable (fun k:ℤ ↦Real.exp (-(2*π^2/(g*A))*(k:ℝ)^2)):=by
  intro H
  have P:0≤ -(2*π^2/(g*A)):=by
    exact neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos (by positivity) (mul_nonpos_of_nonpos_of_nonneg G.le A0.le))
  have Q(k:ℤ):1≤Real.exp (-(2*π^2/(g*A))*(k:ℝ)^2):=Real.one_le_exp (mul_nonneg P (sq_nonneg _))
  have E:Summable (fun _:ℤ ↦(1:ℝ)):=H.of_nonneg_of_le (fun _ ↦by norm_num) Q
  simpa only [summable_const_iff,one_ne_zero] using E
#print axioms shifted_Poisson
#print axioms full_flux_form
#print axioms negative_flux_unsummable
end AdS5CFT4.Localization.SphereU1FluxTheta

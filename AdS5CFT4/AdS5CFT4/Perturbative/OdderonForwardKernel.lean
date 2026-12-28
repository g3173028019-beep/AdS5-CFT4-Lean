import AdS5CFT4.Perturbative.OdderonForwardSpectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! # Actual forward C=-1 heat kernel and diagonal Regge branch
At positive rapidity Y the reduced (spin-minus-one) evolution propagates
real log radius with a Gaussian and its true mass suppression. The
diagonal spectral resolvent has a square-root singularity at its
spin edge. These are the selected *reduced* propagators, not a claim
about external-state impact factors or a physical pole at m=0. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Odderon
open Real Complex MeasureTheory Set Filter
open scoped Topology

def spectral (m t u q:ℝ):ℂ:=(Real.exp (-(q^2+m^2)*t):ℂ)*
    Complex.exp (Complex.I*(u:ℂ)*(q:ℂ))/(2*(Real.pi:ℂ))
def heat (m t u:ℝ):ℝ:=Real.exp (-m^2*t-u^2/(4*t))/(2*Real.sqrt (π*t))

theorem integrate_spectral (m u:ℝ) {t:ℝ} (T:0<t):
    Integrable (spectral m t u) ∧ (∫q:ℝ,spectral m t u q)=(heat m t u:ℂ):=by
  have N:(2*(π:ℂ))≠0:=by exact_mod_cast Real.two_pi_pos.ne'
  let a:ℂ:=(Real.exp (-m^2*t):ℂ)/(2*(π:ℂ))
  have E:(spectral m t u)=(fun q:ℝ=>a*(Complex.exp (Complex.I*(u:ℂ)*(q:ℂ))*
      Complex.exp (-(t:ℂ)*(q:ℂ)^2))):=by
    funext q
    unfold spectral a
    rw [show -(q^2+m^2)*t= -m^2*t+ -t*q^2 by ring,Real.exp_add]
    push_cast
    ring
  rw [E]
  have B:0<(t:ℂ).re:=by simpa using T
  have I:Integrable (fun q:ℝ=>Complex.exp (Complex.I*(u:ℂ)*(q:ℂ))*
      Complex.exp (-(t:ℂ)*(q:ℂ)^2)):=by
    simp_rw [←Complex.exp_add,show ∀q:ℝ,Complex.I*(u:ℂ)*(q:ℂ)+ -(t:ℂ)*(q:ℂ)^2=
      -(t:ℂ)*(q:ℂ)^2+(Complex.I*(u:ℂ))*(q:ℂ)+0 by intro;ring]
    exact integrable_cexp_quadratic B _ _
  refine ⟨I.const_mul a,?_⟩
  rw [integral_const_mul,fourierIntegral_gaussian B (u:ℂ)]
  have R:((Real.sqrt (π/t):ℝ):ℂ)=((π:ℂ)/(t:ℂ))^(1/2:ℂ):=by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    norm_num
  rw [←R,←show ((Real.exp (-u^2/(4*t)):ℝ):ℂ)=
      Complex.exp (-(u:ℂ)^2/(4*(t:ℂ))) by push_cast; rfl]
  unfold a heat
  rw [show -m^2*t-u^2/(4*t)= -m^2*t+ -u^2/(4*t) by ring,Real.exp_add]
  push_cast
  have P:0<π*t:=by positivity
  have D:Real.sqrt (π/t)*Real.sqrt (π*t)=π:=by
    rw [←Real.sqrt_mul (by positivity:0≤π/t),show π/t*(π*t)=π^2 by field_simp [T.ne'] <;>ring,
      Real.sqrt_sq pi_pos.le]
  have F:((Real.sqrt (π/t):ℝ):ℂ)/(2*(π:ℂ))=1/(2*(Real.sqrt (π*t):ℝ):ℂ):=by
    have H:Real.sqrt (π/t)/(2*π)=1/(2*Real.sqrt (π*t)):=by
      field_simp [pi_ne_zero,(sqrt_pos.mpr P).ne']
      nlinarith only [D]
    exact_mod_cast H
  calc
    _=(Complex.exp (-(m:ℂ)^2*t)*Complex.exp (-(u:ℂ)^2/(4*t)))*
      (((Real.sqrt (π/t):ℝ):ℂ)/(2*(π:ℂ))):=by ring
    _=_:=by rw [F];ring

theorem heat_mass (m:ℝ) {t:ℝ} (T:0<t):
    Integrable (heat m t)∧(∫u:ℝ,heat m t u)=Real.exp (-m^2*t):=by
  let A:=Real.exp (-m^2*t)/(2*sqrt (π*t))
  have E:heat m t=(fun u=>A*Real.exp (-(1/(4*t))*u^2)):=by
    funext u
    unfold A heat
    rw [show -m^2*t-u^2/(4*t)= -m^2*t+ -(1/(4*t))*u^2 by ring,Real.exp_add]
    ring
  rw [E]
  refine ⟨(integrable_exp_neg_mul_sq (by positivity : 0<1/(4*t))).const_mul A,?_⟩
  rw [integral_const_mul,integral_gaussian,
    show π/(1/(4*t))=2^2*(π*t) by field_simp [T.ne'];ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num:0≤(2:ℝ))]
  unfold A
  field_simp [(sqrt_pos.mpr (show 0<π*t by positivity)).ne']

def muSq (T m j:ℝ):ℝ:=2*T*(j-intercept T m)
def diagonal (T m j q:ℝ):ℝ:=((j-spin T m q)⁻¹)/(2*π)

theorem diagonal_branch {T:ℝ} (TT:0<T) {m j:ℝ} (J:intercept T m<j):
    Integrable (diagonal T m j)∧
      (∫q:ℝ,diagonal T m j q)=T/Real.sqrt (muSq T m j):=by
  let μ:=Real.sqrt (muSq T m j)
  have P:0<muSq T m j:=mul_pos (by positivity) (sub_pos.mpr J)
  have U:0<μ:=sqrt_pos.mpr P
  have V:μ^2=muSq T m j:=sq_sqrt P.le
  have E:diagonal T m j=(fun q=>T/(π*μ^2)*(1+((1/μ)*q)^2)⁻¹):=by
    funext q
    unfold diagonal
    have H: j-spin T m q=(μ^2+q^2)/(2*T):=by
      rw [V];unfold muSq intercept spin
      field_simp [TT.ne'] <;>ring
    rw [H]
    have K:0<μ^2+q^2:=by positivity
    have C:0<1+((1/μ)*q)^2:=by positivity
    field_simp [TT.ne',pi_ne_zero,U.ne',K.ne',C.ne'] <;>ring
  rw [E]
  refine ⟨(integrable_inv_one_add_mul_sq (b:=1/μ) (by positivity : 1/μ≠0)).const_mul _,?_⟩
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity : 0<1/μ)]
  change T/(π*μ^2)*(π/(1/μ))=T/μ
  field_simp [U.ne',pi_ne_zero] <;>ring

end AdS5CFT4.Perturbative.Odderon
#print axioms AdS5CFT4.Perturbative.Odderon.integrate_spectral
#print axioms AdS5CFT4.Perturbative.Odderon.heat_mass
#print axioms AdS5CFT4.Perturbative.Odderon.diagonal_branch

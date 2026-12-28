import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! Literal Γ′ kernel of 1402.0871v3 Eq.(4.9).
The logarithmic Gamma derivative is the actual digamma function.
Every noninteger horizontal strip is pole-free on the real cut;
the genuine recurrence implies the exact Cauchy-kernel shift. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.GammaPrime
open Complex Set
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def reStrip(k:ℤ):Set ℂ:={z|(k:ℝ)<z.re ∧ z.re<(k:ℝ)+1}
def imStrip(k:ℤ):Set ℂ:={z|(k:ℝ)<z.im ∧ z.im<(k:ℝ)+1}

theorem reStrip_open(k:ℤ):IsOpen (reStrip k):=by
  change IsOpen ({z:ℂ|(k:ℝ)<z.re}∩{z:ℂ|z.re<(k:ℝ)+1})
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem reStrip_noPole{k:ℤ}{z:ℂ}(Z:z∈reStrip k)(n:ℕ):z≠ -(n:ℂ):=by
  intro E
  obtain ⟨L,R⟩:=Z
  rw [E] at L R
  simp only [Complex.neg_re,Complex.natCast_re] at L R
  have K:k< -(n:ℤ):=by exact_mod_cast L
  have J:-(n:ℤ)<k+1:=by exact_mod_cast R
  omega

theorem digamma_reStrip_continuousAt{k:ℤ}{z:ℂ}(Z:z∈reStrip k):
    ContinuousAt digamma z:=by
  have A:DifferentiableOn ℂ Gamma (reStrip k):=fun w W=>
    (differentiableAt_Gamma w (reStrip_noPole W)).differentiableWithinAt
  have B:AnalyticAt ℂ Gamma z:=A.analyticAt ((reStrip_open k).mem_nhds Z)
  unfold digamma logDeriv
  exact B.deriv.continuousAt.div B.continuousAt (Gamma_ne_zero (reStrip_noPole Z))

theorem imStrip_nonzero{k:ℤ}{t:ℂ}(T:t∈imStrip k):t≠0:=by
  intro E
  obtain ⟨L,R⟩:=T
  rw [E,Complex.zero_im] at L R
  have A:k<0:=by exact_mod_cast L
  have B:(0:ℤ)<k+1:=by exact_mod_cast R
  omega

theorem arg_plus_strip{k:ℤ}{t:ℂ}(T:t∈imStrip k):I*t+1 ∈ reStrip (-k):=by
  obtain ⟨A,B⟩:=T
  constructor <;> simp [Complex.add_re,Complex.mul_re] <;> linarith

theorem arg_before_strip{k:ℤ}{t:ℂ}(T:t∈imStrip k):I*t ∈ reStrip (-k-1):=by
  obtain ⟨A,B⟩:=T
  constructor <;> simp [Complex.mul_re] <;> linarith

theorem arg_minus_strip{k:ℤ}{t:ℂ}(T:t∈imStrip k):-I*t ∈ reStrip k:=by
  simpa [reStrip,imStrip,Complex.mul_re] using T

def kernel(t:ℂ):ℂ:=(digamma (I*t+1)+digamma (-I*t))/(4*Real.pi)

theorem kernel_continuousAt{k:ℤ}{t:ℂ}(T:t∈imStrip k):ContinuousAt kernel t:=by
  have A:=digamma_reStrip_continuousAt (arg_plus_strip T)
  have B:=digamma_reStrip_continuousAt (arg_minus_strip T)
  have P:ContinuousAt (fun v:ℂ=>I*v+1) t:=by fun_prop
  have Q:ContinuousAt (fun v:ℂ=>-I*v) t:=by fun_prop
  have AP:ContinuousAt (fun v=>digamma (I*v+1)) t:=
    ContinuousAt.comp (f:=fun v:ℂ=>I*v+1) (g:=digamma) A P
  have BQ:ContinuousAt (fun v=>digamma (-I*v)) t:=
    ContinuousAt.comp (f:=fun v:ℂ=>-I*v) (g:=digamma) B Q
  exact (AP.add BQ).div_const _

theorem actual_kernel_logDeriv{k:ℤ}{t:ℂ}(T:t∈imStrip k):
    kernel t=logDeriv (fun v=>Gamma (I*v+1)/Gamma (-I*v)) t/(4*Real.pi*I):=by
  have A:HasDerivAt (fun v:ℂ=>I*v+1) I t:=by
    simpa using (((hasDerivAt_id t).const_mul I).add_const 1)
  have B:HasDerivAt (fun v:ℂ=>-I*v) (-I) t:=by
    simpa using ((hasDerivAt_id t).const_mul (-I))
  have P:=reStrip_noPole (arg_plus_strip T)
  have Q:=reStrip_noPole (arg_minus_strip T)
  have DA:DifferentiableAt ℂ (fun v=>Gamma (I*v+1)) t:=
    DifferentiableAt.comp (f:=fun v:ℂ=>I*v+1) (g:=Gamma) t (differentiableAt_Gamma _ P) A.differentiableAt
  have DB:DifferentiableAt ℂ (fun v=>Gamma (-I*v)) t:=
    DifferentiableAt.comp (f:=fun v:ℂ=>-I*v) (g:=Gamma) t (differentiableAt_Gamma _ Q) B.differentiableAt
  rw [logDeriv_fun_div (f:=fun v:ℂ=>Gamma (I*v+1)) (g:=fun v:ℂ=>Gamma (-I*v))
    t (Gamma_ne_zero P) (Gamma_ne_zero Q) DA DB,A.logDeriv_Gamma P,B.logDeriv_Gamma Q]
  unfold kernel
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero]
  ring

theorem kernel_shift{k:ℤ}{t:ℂ}(T:t∈imStrip k):
    kernel (t+I)-kernel t= -(1:ℂ)/(2*Real.pi*I*t):=by
  have N:=imStrip_nonzero T
  have A:I*(t+I)+1=I*t:=by rw [mul_add,I_mul_I];ring
  have B:-I*(t+I)=-I*t+1:=by rw [mul_add,show (-I)*I=1 by rw [neg_mul,I_mul_I,neg_neg]]
  have P:=digamma_apply_add_one (I*t) (reStrip_noPole (arg_before_strip T))
  have Q:=digamma_apply_add_one (-I*t) (reStrip_noPole (arg_minus_strip T))
  unfold kernel
  rw [A,B,P,Q]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,I_ne_zero,N]
  ring

#print axioms actual_kernel_logDeriv
#print axioms kernel_shift
end AdS5CFT4.Perturbative.QSC.GammaPrime

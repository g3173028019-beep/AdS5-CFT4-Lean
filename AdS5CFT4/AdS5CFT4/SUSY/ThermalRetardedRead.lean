import AdS5CFT4.SUSY.ThermalResponseDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual retarded real-time response of the finite
thermal Lehmann packet: the causal integral G_R(z)
=−i∫₀∞ e^{izt}⟨[O(t),O(0)]⟩ dt is evaluated in
its genuine convergent upper half-plane. Summability
of the original matrix-element reference controls the
infinite transition sum and integral exchange. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalLehmann
open Real Complex Filter Set MeasureTheory
open scoped Topology

def retardedRate(d:Data)(p:Pair)(z:ℂ):ℂ:=Complex.I*(z-(gap d p:ℂ))

lemma retardedRate_real(d:Data)(p:Pair)(z:ℂ):(retardedRate d p z).re= -z.im:=by
  simp [retardedRate,Complex.mul_re]

def retardedKernel(d:Data)(p:Pair)(z:ℂ)(t:ℝ):ℂ:=
  (signedWeight d p:ℂ)*Complex.exp (retardedRate d p z*(t:ℂ))

lemma retardedKernel_norm(d:Data)(p:Pair)(z:ℂ)(t:ℝ):
    ‖retardedKernel d p z t‖=‖signedWeight d p‖*Real.exp (-z.im*t):=by
  rw [retardedKernel,norm_mul,Complex.norm_real,Complex.norm_exp,Complex.mul_re,
    retardedRate_real]
  simp

lemma retardedKernel_integrable(d:Data)(p:Pair){z:ℂ}(Z:0<z.im):
    IntegrableOn (retardedKernel d p z) (Ioi (0:ℝ)):=by
  unfold retardedKernel
  exact (integrableOn_exp_mul_complex_Ioi (by rw [retardedRate_real];linarith) 0).const_mul _

lemma actual_retarded_kernel(d:Data)(p:Pair){z:ℂ}(Z:0<z.im):
    -Complex.I*(∫t in Ioi (0:ℝ),retardedKernel d p z t)=
      (signedWeight d p:ℂ)/(z-(gap d p:ℂ)):=by
  unfold retardedKernel
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (by rw [retardedRate_real];linarith),
    ofReal_zero,mul_zero,Complex.exp_zero]
  unfold retardedRate
  have H:z-(gap d p:ℂ)≠0:=by
    intro E
    have J:=congrArg Complex.im E
    simp at J
    linarith
  field_simp [H]

lemma integratedKernelNorm(d:Data)(p:Pair){z:ℂ}(Z:0<z.im):
    (∫ t in Ioi (0:ℝ),‖retardedKernel d p z t‖)=‖signedWeight d p‖/z.im:=by
  simp_rw [retardedKernel_norm]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -z.im<0)]
  simp
  ring

def retarded(d:Data)(z:ℂ):ℂ:=
  -Complex.I*(∫t in Ioi (0:ℝ),Complex.exp (Complex.I*z*(t:ℂ))*commutator d t)

def resolventCell(d:Data)(p:Pair)(z:ℂ):ℂ:=(signedWeight d p:ℂ)/(z-(gap d p:ℂ))

lemma retarded_integrand_read(d:Data)(z:ℂ)(t:ℝ):
    Complex.exp (Complex.I*z*(t:ℂ))*commutator d t=∑'p,retardedKernel d p z t:=by
  rw [actual_commutator_sum,←tsum_mul_left]
  apply tsum_congr
  intro p
  unfold densityCell oscillation retardedKernel retardedRate
  rw [←mul_assoc,mul_comm (Complex.exp (Complex.I*z*(t:ℂ))) _,mul_assoc,←Complex.exp_add]
  congr 2
  ring

theorem actual_retarded_response(d:Data){z:ℂ}(Z:0<z.im):
    retarded d z=∑'p,resolventCell d p z:=by
  unfold retarded
  simp_rw [retarded_integrand_read]
  rw [←integral_tsum_of_summable_integral_norm (fun p=>retardedKernel_integrable d p Z) ?_,←tsum_mul_left]
  · exact tsum_congr (fun p=>actual_retarded_kernel d p Z)
  · simp_rw [integratedKernelNorm d _ Z]
    exact (actual_signed_absolute d).div_const _

lemma actual_resolvent_bound(d:Data)(p:Pair){z:ℂ}(Z:0<z.im):
    ‖resolventCell d p z‖≤‖signedWeight d p‖/z.im:=by
  have H:z.im≤‖z-(gap d p:ℂ)‖:=by
    have J:=Complex.abs_im_le_norm (z-(gap d p:ℂ))
    simpa [abs_of_pos Z] using J
  unfold resolventCell
  rw [norm_div,Complex.norm_real]
  exact div_le_div_of_nonneg_left (abs_nonneg _) Z H

theorem actual_resolvent_absolute(d:Data){z:ℂ}(Z:0<z.im):
    Summable (fun p=>‖resolventCell d p z‖):=
  ((actual_signed_absolute d).div_const z.im).of_nonneg_of_le (fun _=>norm_nonneg _)
    (fun p=>actual_resolvent_bound d p Z)

#print axioms actual_retarded_kernel
#print axioms actual_retarded_response
#print axioms actual_resolvent_absolute
end AdS5CFT4.SUSY.ThermalLehmann

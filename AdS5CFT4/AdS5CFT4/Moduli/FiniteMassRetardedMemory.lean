import AdS5CFT4.Moduli.FiniteMassRetardedWave
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Genuine one-sided Fourier transform of the finite-mass
endpoint relaxation kernel. Analytic retarded half-plane and
real time causality follow from the actual positive exponential
lag measure, not just a pole prescription. -/
noncomputable section
namespace AdS5CFT4.Moduli.FiniteMassResponse
open Real Complex Set MeasureTheory
open scoped ComplexConjugate

def lagKernel(zm s:ℝ):ℝ:=Real.exp (-s/zm)/zm
def laplaceRate(w:ℂ)(zm:ℝ):ℂ:=Complex.I*w-1/(zm:ℂ)
def memoryFourier(zm:ℝ)(w:ℂ):ℂ:=∫s:ℝ in Ioi 0,
  (lagKernel zm s:ℂ)*Complex.exp (Complex.I*w*(s:ℂ))

theorem rate_negative {zm:ℝ}(zp:0<zm)(w:ℂ)(hi:0≤w.im):
    (laplaceRate w zm).re<0:=by
  unfold laplaceRate
  simp [Complex.mul_re,Complex.div_ofReal_re]
  have d:0<zm⁻¹:=inv_pos.mpr zp
  linarith

theorem lag_fourier_point(w:ℂ)(zm s:ℝ):
    (lagKernel zm s:ℂ)*Complex.exp (Complex.I*w*(s:ℂ))=
      1/(zm:ℂ)*Complex.exp (laplaceRate w zm*(s:ℂ)):=by
  unfold lagKernel laplaceRate
  push_cast
  calc
    _=(1/(zm:ℂ))*(Complex.exp (-(s:ℂ)/zm)*Complex.exp (Complex.I*w*(s:ℂ))):=by ring
    _=_:=by rw [←Complex.exp_add];congr 1;congr 1;ring

theorem actual_memory_integrable {zm:ℝ}(zp:0<zm)(w:ℂ)(hi:0≤w.im):
    IntegrableOn (fun s:ℝ=>(lagKernel zm s:ℂ)*Complex.exp (Complex.I*w*(s:ℂ))) (Ioi 0):=by
  simp_rw [lag_fourier_point]
  exact (integrableOn_exp_mul_complex_Ioi (rate_negative zp w hi) 0).const_mul _

theorem actual_memory_transform {zm:ℝ}(zp:0<zm)(w:ℂ)(hi:0≤w.im):
    memoryFourier zm w=1/denominator w zm:=by
  unfold memoryFourier
  simp_rw [lag_fourier_point]
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (rate_negative zp w hi) 0]
  have Z:(zm:ℂ)≠0:=by exact_mod_cast zp.ne'
  have R:laplaceRate w zm≠0:=by intro h;simpa [h] using rate_negative zp w hi
  have D:=denominator_nonzero zp w hi
  unfold laplaceRate denominator at *
  norm_num
  field_simp [Z,R,D] <;>ring_nf
  rw [show -1+(zm:ℂ)*Complex.I*w= -(1-(zm:ℂ)*Complex.I*w) by ring,inv_neg,neg_neg]

theorem causal_kernel_normalized {zm:ℝ}(zp:0<zm):
    (∫s:ℝ in Ioi 0,lagKernel zm s)=1:=by
  have H:=actual_memory_transform zp 0 (by simp)
  unfold memoryFourier denominator at H
  simp only [mul_zero,zero_mul,sub_zero,Complex.exp_zero,mul_one,div_one,integral_complex_ofReal] at H
  exact_mod_cast H

theorem actual_response_from_causal_kernel(T L:ℝ){zm:ℝ}(zp:0<zm)(w:ℂ)(hi:0≤w.im):
    applied T L zm w= -(mass T L zm:ℂ)*w^2*memoryFourier zm w:=by
  rw [exact_applied_force T L zp,actual_memory_transform zp w hi]
  ring

#print axioms actual_memory_integrable
#print axioms actual_memory_transform
#print axioms causal_kernel_normalized
#print axioms actual_response_from_causal_kernel
end AdS5CFT4.Moduli.FiniteMassResponse

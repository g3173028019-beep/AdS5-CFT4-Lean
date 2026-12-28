import AdS5CFT4.Moduli.LLMBargmannLLMReadout
import AdS5CFT4.Moduli.LLMProbeKernelBound
/-! Sharper finite-rank LLM scalar fluctuation bound. The Pauli
bound on the actual coherent symbol and the independently measured
L² Poisson kernel improve the earlier uniform-envelope estimate. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Finset
open scoped BigOperators
lemma actual_scaled_fill_range{N:ℕ}(u:Fin N→ℕ)(p:ℂ):
 0≤scaledOccupation u p ∧ scaledOccupation u p≤1:=by
 unfold scaledOccupation
 rw [coherent_trace]
 constructor
 · exact sum_nonneg (fun n _=>weights_nonneg (sq_nonneg _) n)
 · rw [←(weights_sum (sq_nonneg ‖sqrt (N:ℝ) • p‖)).tsum_eq]
   exact (weights_sum (sq_nonneg _)).summable.sum_le_tsum _ (fun n _=>weights_nonneg (sq_nonneg _) n)
lemma actual_scaled_fill_cont{N:ℕ}(u:Fin N→ℕ):Continuous (scaledOccupation u):=by
 unfold scaledOccupation
 simp_rw [coherent_trace]
 unfold LLM.weight
 fun_prop
lemma scaled_kernel_square_bound{N:ℕ}(u:Fin N→ℕ)(w:ℂ){y:ℝ}(hy:0<y):
 (∫p:ℂ,(K y (w-p))^2*scaledOccupation u p)≤1/(3*π*y^2):=
 weighted_square_kernel_bound (scaledOccupation u) (actual_scaled_fill_cont u)
   (fun p=>(actual_scaled_fill_range u p).1) (fun p=>(actual_scaled_fill_range u p).2) w hy
theorem actual_probe_square_scaling{N:ℕ}(Np:0<N)(u:Fin N→ℕ)(w:ℂ)(y:ℝ):
 (∫z:ℂ,(localProbe N w y z)^2*coherentFill (occupiedSet u) z)/π=
 π*(N:ℝ)*(∫p:ℂ,(K y (w-p))^2*scaledOccupation u p):=by
 let f:=fun z:ℂ=>(localProbe N w y z)^2*coherentFill (occupiedSet u) z
 have E:=Measure.integral_comp_smul_of_nonneg (volume:Measure ℂ) f (sqrt (N:ℝ)) (hR:=sqrt_nonneg _)
 simp only [Complex.finrank_real_complex,sq_sqrt (by positivity:(0:ℝ)≤N),smul_eq_mul] at E
 have P(p:ℂ):f ((sqrt (N:ℝ)) • p)=π^2*((K y (w-p))^2*scaledOccupation u p):=by
  unfold f localProbe scaledOccupation
  rw [inverse_scale_point Np]
  ring
 simp_rw [P] at E
 rw [integral_const_mul] at E
 change π^2*(∫p:ℂ,(K y (w-p))^2*scaledOccupation u p)=(N:ℝ)⁻¹*
   (∫z:ℂ,(localProbe N w y z)^2*coherentFill (occupiedSet u) z) at E
 have H:=congrArg (fun a:ℝ=>(N:ℝ)*a) E
 field_simp [show (N:ℝ)≠0 by positivity] at H
 apply (div_eq_iff pi_ne_zero).mpr
 linarith only [H]
theorem actual_local_square_trace{N:ℕ}(Np:0<N){u:Fin N→ℕ}(hu:Function.Injective u)(w:ℂ){y:ℝ}(hy:0<y):
 (traceProbe u (prodTest (realTest (localProbe N w y)) (realTest (localProbe N w y)))).re≤(N:ℝ)/(3*y^2):=by
 let f:=localProbe N w y
 have C:Continuous f:=physical_probe_cont N w hy
 have B:∀z,|f z|≤1/y^2:=physical_probe_bound N w hy
 have J:=realTest_product_good u f C (by positivity:0≤1/y^2) B
 have E:prodTest (realTest f) (realTest f)=realTest (fun z=>f z^2):=by
  funext z
  simp [prodTest,realTest,pow_two]
 change (traceProbe u (prodTest (realTest f) (realTest f))).re≤_
 rw [E]
 rw [E] at J
 rw [actual_trace_Husimi hu _ J,actual_probe_square_scaling Np u w y]
 calc
  _≤π*(N:ℝ)*(1/(3*π*y^2)):=mul_le_mul_of_nonneg_left (scaled_kernel_square_bound u w hy) (by positivity)
  _=_:=by field_simp [pi_ne_zero,hy.ne'] <;>ring
theorem actual_empirical_sharper_variance{n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u)(w:ℂ){y:ℝ}(hy:0<y):
 (variance u (empiricalZ (n+2) w y)).re≤1/(3*((n+2:ℕ):ℝ)*y^2):=by
 let N:=n+2
 let f:=localProbe N w y
 have C:Continuous f:=physical_probe_cont N w hy
 have B:∀z,|f z|≤1/y^2:=physical_probe_bound N w hy
 have hF:=realTest_good u f C B
 have hFF:=realTest_product_good u f C (by positivity:0≤1/y^2) B
 have E:(connected u (realTest f) (realTest f)).re≤(N:ℝ)/(3*y^2):=by
  rw [actual_connected hu hF hF hFF,Complex.sub_re]
  have A:=actual_local_square_trace (N:=N) (by unfold N;omega) hu w hy
  have X:=exchange_nonnegative u f
  exact (sub_le_self _ X).trans A
 unfold empiricalZ
 rw [affine_variance hu (actual_stat_int hF) (actual_product_int hF hF hFF),variance_stat]
 change (((-((1/(N:ℝ):ℝ):ℂ))^2)*connected u (realTest f) (realTest f)).re≤_
 rw [←Complex.ofReal_neg,←Complex.ofReal_pow,Complex.mul_re]
 simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 calc
  _≤(-(1/(N:ℝ)))^2*((N:ℝ)/(3*y^2)):=mul_le_mul_of_nonneg_left E (sq_nonneg _)
  _=_:=by
   change (-(1/(N:ℝ)))^2*((N:ℝ)/(3*y^2))=1/(3*(N:ℝ)*y^2)
   field_simp [show (N:ℝ)≠0 by unfold N;positivity,hy.ne']
   <;>ring
#print axioms actual_local_square_trace
#print axioms actual_empirical_sharper_variance
end AdS5CFT4.Moduli.LLM.Probe

import AdS5CFT4.Localization.BoundaryFlavorLimit
import AdS5CFT4.Localization.BoundaryNeumannQuadraticSource
/-! The actual quadratic-source open Laplace domain of the
boundary-fundamental hemisphere, at every positive finite width.
No derivative of a large-flavour error term. -/
noncomputable section
open Real Filter MeasureTheory ProbabilityTheory ENNReal Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryFlavor
open BoundaryNeumann MassRadius
def precRho{N:ℕ}(q:ℕ)(b:ℝ)(x:cartan N):ℝ:=
  physicalDensity (precWidth b) q x
def part(N q:ℕ)(b:ℝ):ℝ:=∫x:cartan N,precRho q b x
def μ(N q:ℕ)(b:ℝ):Measure (cartan N):=volume.withDensity (fun x↦ENNReal.ofReal (precRho q b x))
theorem prec_form{N:ℕ}(q:ℕ){b:ℝ}(B:0<b)(x:cartan N):
    precRho q b x=exp (-b*halfsq x)*(Matrix.vandermonde x).det*hyper (2*π) x*rawMatter q x:=by
  unfold precRho physicalDensity
  rw [show rawDensity (precWidth b) (2*π) x=precDensity b (2*π) x from rfl,precDensity_form B]
theorem prec_nonneg{N:ℕ}(q:ℕ)(b:ℝ)(x:cartan N):0≤precRho q b x:=by
  unfold precRho physicalDensity
  exact mul_nonneg (raw_nonneg _ (by positivity) x) (by unfold rawMatter;positivity)
theorem prec_meas(N q:ℕ)(b:ℝ):Measurable (precRho (N:=N) q b):=by
  unfold precRho physicalDensity
  apply Measurable.mul (raw_meas _ _)
  unfold rawMatter
  fun_prop (disch:=intro;positivity)
theorem width_recover{σ:ℝ}{q:ℕ}(Q:0<q):width (π*sqrt q*σ) q=σ:=by
  unfold width
  field_simp [pi_ne_zero,show sqrt (q:ℝ)≠0 from ne_of_gt (sqrt_pos.mpr (by exact_mod_cast Q))]
theorem prec_L1(N:ℕ){q:ℕ}(Q:0<q){b:ℝ}(B:0<b):Integrable (precRho (N:=N) q b):=by
  let a:=π*sqrt q*precWidth b
  have Q':(0:ℝ)<q:=by exact_mod_cast Q
  have A:0<a:=by
    dsimp [a]
    positivity [precWidth_pos B]
  have H:=physical_integrable N A Q 0
  change Integrable (fun x:cartan N↦physicalDensity (precWidth b) q x)
  simpa [a,width_recover Q] using H
theorem source_shift{N:ℕ}(q:ℕ){b t:ℝ}(B:0<b)(T:t<b)(x:cartan N):
    exp (t*halfsq x)*precRho q b x=precRho q (b-t) x:=by
  rw [prec_form q B,prec_form q (sub_pos.mpr T)]
  rw [←mul_assoc,←mul_assoc,←mul_assoc,←exp_add]
  congr 4
  ring
theorem shifted_integrable(N:ℕ){q:ℕ}(Q:0<q){b t:ℝ}(B:0<b)(T:t<b):
    Integrable (fun x:cartan N↦exp (t*halfsq x)) (μ N q b):=by
  unfold μ
  rw [integrable_withDensity_iff_integrable_smul₀' (f:=fun x:cartan N↦ENNReal.ofReal (precRho q b x))
    ((ENNReal.measurable_ofReal.comp (prec_meas N q b)).aemeasurable) (by simp)]
  apply (prec_L1 N Q (sub_pos.mpr T)).congr
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (prec_nonneg q b x),smul_eq_mul,mul_comm,source_shift q B T]
theorem exp_domain(N:ℕ){q:ℕ}(Q:0<q){b:ℝ}(B:0<b):
    Iio b⊆interior (integrableExpSet (halfsq (n:=N)) (μ N q b)):=by
  apply interior_maximal _ isOpen_Iio
  intro t T
  exact shifted_integrable N Q B T
theorem measured_mgf(N q:ℕ){b t:ℝ}(B:0<b)(T:t<b):
    mgf halfsq (μ N q b) t=part N q (b-t):=by
  unfold μ mgf part
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:cartan N↦ENNReal.ofReal (precRho q b x))
    (ENNReal.measurable_ofReal.comp (prec_meas N q b)) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (prec_nonneg q b _),smul_eq_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_comm,source_shift q B T]
theorem true_moment(N q:ℕ)(b:ℝ)(k:ℕ):
    (∫x:cartan N,(halfsq x)^k ∂μ N q b)=
      (∫x:cartan N,precRho q b x*(halfsq x)^k):=by
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul (f:=fun x:cartan N↦ENNReal.ofReal (precRho q b x))
    (ENNReal.measurable_ofReal.comp (prec_meas N q b)) (by simp)]
  simp_rw [ENNReal.toReal_ofReal (prec_nonneg q b _),smul_eq_mul]
theorem mass_real(N q:ℕ){b:ℝ}(B:0<b):(μ N q b).real univ=part N q b:=by
  simpa [mgf_zero'] using measured_mgf N q B (t:=0) B
#print axioms shifted_integrable
#print axioms measured_mgf
#print axioms true_moment
end AdS5CFT4.Localization.BoundaryFlavor

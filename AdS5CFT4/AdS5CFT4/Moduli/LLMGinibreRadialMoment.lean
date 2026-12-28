import AdS5CFT4.Moduli.LLMGinibreRotation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-! The Kth moment of the squared length of (n+1) independent complex
oscillator amplitudes is (n+K)!/n!. Radial gamma integration plus
the *actual* normalization of the entry product fixes the prefactor. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Ginibre
open AdS5CFT4.Protected.Gaussian (ensemble)
open Real MeasureTheory Set Metric
open scoped Topology ENNReal BigOperators
def lengthMoment(n k:ℕ):ℝ:=∫x:Fin (n+1)→ℂ, ‖pack _ x‖^(2*k) ∂ensemble _
def radialScale(n:ℕ):ℝ:=π⁻¹^(n+1)*(2*(n+1))*(haar (Fin (n+1))).real (ball 0 1)/2
theorem scalar_gamma(n k:ℕ):
    (∫r in Ioi (0:ℝ),r^(2*(n+1)-1)*(exp (-(r^2))*r^(2*k)))=((n+k).factorial:ℝ)/2:=by
  let d:=2*(n+1)-1+2*k
  have ex(r:ℝ):r^(2*(n+1)-1)*(exp (-(r^2))*r^(2*k))=r^d*exp (-(r^2)):=by unfold d;rw [pow_add];ring
  simp_rw [ex]
  have g:=integral_rpow_mul_exp_neg_rpow (p:=(2:ℝ)) (q:=(d:ℝ)) (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) d])
  rw [show ((d:ℝ)+1)/2=((n+k:ℕ):ℝ)+1 by
    have ed:d=2*(n+k)+1:=by unfold d;omega
    rw [ed];push_cast;ring,Real.Gamma_nat_eq_factorial] at g
  simpa only [Real.rpow_natCast,Real.rpow_two,one_div,inv_mul_eq_div] using g

private theorem joint_meas(ι:Type*)[Fintype ι]:Measurable (joint (ι:=ι)):=by
  unfold joint;apply Finset.measurable_prod;intro i _
  exact AdS4CFT3.D4FluxActualBargmannProbabilityMeasure.density_measurable.comp (measurable_pi_apply i)
private theorem dimension_vec(n:ℕ):Module.finrank ℝ (Vec (Fin (n+1)))=2*(n+1):=by
  rw [←Module.finrank_mul_finrank ℝ ℂ (Vec (Fin (n+1))),Complex.finrank_real_complex,finrank_euclideanSpace]
  simp
private def rawRad(n k:ℕ):ℝ:=∫v:Vec (Fin (n+1)), exp (-‖v‖^2)*‖v‖^(2*k) ∂haar _
private theorem as_integral(n k:ℕ):
    lengthMoment n k=π⁻¹^(n+1)*rawRad n k:=by
  let g:Vec (Fin (n+1))→ℝ:=fun v↦exp (-‖v‖^2)*‖v‖^(2*k)
  let ι:=Fin (n+1)
  have id(x:ι→ℂ):joint x • ‖pack ι x‖^(2*k)=π⁻¹^(n+1)*g (pack ι x):=by
    change (joint x:ℝ)*‖pack ι x‖^(2*k)=_
    rw [radial_joint];unfold g;rw [pack_norm,Fintype.card_fin];ring
  change (∫x:ι→ℂ,‖pack ι x‖^(2*k) ∂ensemble ι)=_
  rw [joint_density ι]
  rw [integral_withDensity_eq_integral_smul (μ:=(volume:Measure (ι→ℂ))) (joint_meas ι) (fun x↦‖pack ι x‖^(2*k))]
  calc
    _=∫x:ι→ℂ,π⁻¹^(n+1)*g (pack ι x):=integral_congr_ae (Filter.Eventually.of_forall id)
    _=π⁻¹^(n+1)*(∫v:Vec ι,g v ∂haar ι):=by
      rw [integral_const_mul];exact congrArg _ ((pack_preserves ι).integral_comp' g)
    _=_:=rfl
private theorem radial_eval(n k:ℕ): rawRad n k =
     (2*(n+1):ℝ)*(haar (Fin (n+1))).real (ball 0 1)*(((n+k).factorial:ℝ)/2):=by
  let f:ℝ→ℝ:=fun r↦exp (-(r^2))*r^(2*k)
  have h:=integral_fun_norm_addHaar (haar (Fin (n+1))) f
  change (∫v:Vec (Fin (n+1)),f ‖v‖ ∂haar _)=_
  rw [h,dimension_vec];simp only [nsmul_eq_mul,smul_eq_mul,f,scalar_gamma];push_cast;ring
theorem unnormalized_length(n k:ℕ):lengthMoment n k=radialScale n*((n+k).factorial:ℝ):=by
  rw [as_integral,radial_eval];unfold radialScale;ring

theorem gamma_moment(n k:ℕ):lengthMoment n k=((n+k).factorial:ℝ)/n.factorial:=by
  haveI:IsProbabilityMeasure (ensemble (Fin (n+1))):=by unfold ensemble;infer_instance
  have normed:lengthMoment n 0=1:=by simp [lengthMoment]
  have zero:=unnormalized_length n 0
  rw [normed,Nat.add_zero] at zero
  rw [unnormalized_length];apply (eq_div_iff (by positivity:(n.factorial:ℝ)≠0)).mpr
  calc
    _=((n+k).factorial:ℝ)*(radialScale n*(n.factorial:ℝ)):=by ring
    _=_:=by rw [←zero,mul_one]
theorem length_integrable(n k:ℕ):
    Integrable (fun x:Fin (n+1)→ℂ↦‖pack _ x‖^(2*k)) (ensemble _):=by
  by_contra h
  have p:=gamma_moment n k
  rw [lengthMoment,integral_undef h] at p
  exact (ne_of_lt (by positivity:0<((n+k).factorial:ℝ)/n.factorial)) p

theorem enn_length(n k:ℕ):
    (∫⁻x:Fin (n+1)→ℂ,ENNReal.ofReal (‖pack _ x‖^(2*k)) ∂ensemble _)=
      ENNReal.ofReal (((n+k).factorial:ℝ)/n.factorial):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (length_integrable n k) (by filter_upwards with x;positivity)]
  exact congrArg ENNReal.ofReal (gamma_moment n k)
#print axioms gamma_moment
#print axioms enn_length
end AdS5CFT4.Moduli.LLM.Ginibre

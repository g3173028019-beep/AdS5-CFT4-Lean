import AdS5CFT4.Localization.MassStrongLogVandermonde
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-! The true Weyl-log variance is a derivative of the genuine
Dyson beta partition, not an assumed special-function formula.
A separate conditional theorem permits the classical Gaussian
Mehta integral to be supplied afterwards. -/
noncomputable section
open Real Filter Set MeasureTheory Finset ProbabilityTheory MvPolynomial
open scoped Topology ENNReal
namespace AdS5CFT4.Localization.MassStrongCurvature

def weylLog{N:ℕ}(x:cartan N):ℝ:=log (weylWeight x)
def betaPartition(N:ℕ)(t:ℝ):ℝ:=∫x:cartan N,(weylWeight x)^(1+t) ∂gaussianCartan N

theorem weight_pos_regular{N:ℕ}{x:cartan N}(H:Function.Injective x):
    0<weylWeight x:=by
  rw [weylWeight_differences]
  have E:(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))≠0:=prod_ne_zero_iff.mpr (fun i _=>
    prod_ne_zero_iff.mpr (fun j J=>sub_ne_zero.mpr (fun h=>(ne_of_gt (Finset.mem_Ioi.mp J)) (H h))))
  exact sq_pos_of_ne_zero E
theorem weight_measurable(N:ℕ):Measurable (weylWeight:cartan N→ℝ):=by
  rw [show (weylWeight:cartan N→ℝ)=(fun x=>(∏i:Fin N,∏j∈Finset.Ioi i,(x j-x i))^2) from funext weylWeight_differences]
  fun_prop

theorem weight_sq_integrable(N:ℕ):Integrable (fun x:cartan N=>weylWeight x^2) (gaussianCartan N):=by
  have H:=MatrixStein.integrableP ((MatrixStein.z N)^2)
  simpa only [map_pow,MatrixStein.z_eval] using H

theorem beta_l1(N:ℕ){t:ℝ}(T:t∈Ioo (-1/2:ℝ) (1/2)):
    Integrable (fun x:cartan N=>(weylWeight x)^(1+t)) (gaussianCartan N):=by
  apply Integrable.mono' ((integrable_const (1:ℝ)).add (weight_sq_integrable N))
    ((Real.continuous_rpow_const (by linarith [T.1] : 0 ≤ 1+t)).measurable.comp (weight_measurable N)).aestronglyMeasurable
  filter_upwards [InverseGap.regular_ae N] with x H
  have P:=weight_pos_regular H
  rw [Real.norm_eq_abs]
  change |weylWeight x ^ (1+t)| ≤ 1+weylWeight x^2
  rw [abs_of_pos (rpow_pos_of_pos P _)]
  by_cases U:weylWeight x≤1
  · exact (rpow_le_one P.le U (by linarith [T.1])).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have E:1≤weylWeight x:=le_of_not_ge U
    have B:=rpow_le_rpow_of_exponent_le E (show 1+t≤(2:ℝ) by linarith [T.2])
    rw [rpow_two] at B
    exact B.trans (le_add_of_nonneg_left zero_le_one)

theorem exp_weight_eq{N:ℕ}{x:cartan N}(H:Function.Injective x)(t:ℝ):
    weylWeight x*exp (t*weylLog x)=(weylWeight x)^(1+t):=by
  have P:=weight_pos_regular H
  unfold weylLog
  rw [rpow_add P,rpow_one,rpow_def_of_pos P,mul_comm t]
theorem weylLog_exp_integrable(N:ℕ){t:ℝ}(T:t∈Ioo (-1/2:ℝ) (1/2)):
    Integrable (fun x:cartan N=>exp (t*weylLog x)) (weylMeasure N):=by
  rw [weylMeasure,integrable_withDensity_iff_integrable_smul₀'
      (f:=fun x:cartan N=>ENNReal.ofReal (weylWeight x))
      (ENNReal.measurable_ofReal.comp (weight_measurable N)).aemeasurable (by simp)]
  apply (beta_l1 N T).congr
  filter_upwards [InverseGap.regular_ae N] with x H
  change _=(ENNReal.ofReal (weylWeight x)).toReal*exp (t*weylLog x)
  rw [ENNReal.toReal_ofReal (weight_pos_regular H).le,exp_weight_eq H]

theorem weylLog_exp_neighborhood(N:ℕ):
    (0:ℝ)∈interior (integrableExpSet (weylLog (N:=N)) (weylMeasure N)):=by
  rw [mem_interior_iff_mem_nhds]
  exact Filter.mem_of_superset (Ioo_mem_nhds (by norm_num : (-1/2:ℝ)<0) (by norm_num : (0:ℝ)<1/2))
    (fun t T=>weylLog_exp_integrable N T)

theorem mgf_beta(N:ℕ)(t:ℝ):mgf (weylLog (N:=N)) (weylMeasure N) t=betaPartition N t:=by
  unfold mgf betaPartition
  rw [integral_weylMeasure]
  exact integral_congr_ae ((InverseGap.regular_ae N).mono (fun x H=>exp_weight_eq H t))

theorem beta_variance(N:ℕ):
    iteratedDeriv 2 (fun t=>log (betaPartition N t)) 0=normVariance N weylLog:=by
  have H:=weylLog_exp_neighborhood N
  have E:cgf (weylLog (N:=N)) (weylMeasure N)=(fun t=>log (betaPartition N t)):=by
    funext t;unfold cgf;rw [mgf_beta]
  rw [←E,iteratedDeriv_two_cgf H,deriv_cgf_zero H,mgf_zero']
  have P:(weylMeasure N).real Set.univ=partition N:=by
    have J:=MassLinear.measure_one N
    rw [integral_const] at J
    simpa [smul_eq_mul] using J
  simp [normVariance,P]

/-- Classical Gaussian Mehta value, deliberately a separate
    identity input; gamma functions here have their actual analytic
    definitions, not values assigned to make the variance match. -/
def mehtaGamma(N:ℕ)(t:ℝ):ℝ:=
    (∏j:Fin N,Real.Gamma (1+(j.val+1:ℝ)*(1+t)))/(Real.Gamma (2+t))^N

theorem conditional_mehta_variance(N:ℕ)
    (M:betaPartition N =ᶠ[𝓝 (0:ℝ)] mehtaGamma N):
    normVariance N weylLog=iteratedDeriv 2 (fun t=>log (mehtaGamma N t)) 0:=by
  rw [←beta_variance]
  exact (M.fun_comp log).iteratedDeriv_eq 2

#print axioms weylLog_exp_neighborhood
#print axioms beta_variance
#print axioms conditional_mehta_variance
end AdS5CFT4.Localization.MassStrongCurvature

import AdS5CFT4.Perturbative.BESPhysicalMomentumJetContinuity
import AdS5CFT4.Perturbative.BESAllBesselDifferential
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Genuine coupling derivative of every actual BES thermal
coefficient, with uniform control over the full charge indices.
This fills the g-derivative gap of the previous same-mode branch. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def jPrime(n:ℕ)(x:ℝ):ℝ:=allJ n x-allJ (n+2) x
theorem jPrime_bound(n:ℕ)(x:ℝ):|jPrime n x|≤2:=by
  unfold jPrime
  exact (abs_sub _ _).trans (by linarith [allJ_raw_bound n x,allJ_raw_bound (n+2) x])

def allKernelG(g:ℝ)(n m:ℕ)(t:ℝ):ℝ:=
    (jPrime n (g*t)*allJ (m+1) (g*t)+allJ (n+1) (g*t)*jPrime m (g*t))/(exp t-1)

theorem kernelG_meas(g:ℝ)(n m:ℕ):Measurable (allKernelG g n m):=by
  have J(k:ℕ):Continuous (fun t:ℝ=>allJ k (g*t)):=(allJ_cont k).comp (continuous_const.mul continuous_id)
  unfold allKernelG jPrime
  exact ((((J n).sub (J (n+2))).mul (J (m+1))).add ((J (n+1)).mul ((J m).sub (J (m+2))))).measurable.div (by fun_prop)

theorem kernelG_bound(g:ℝ)(n m:ℕ){t:ℝ}(T:0<t):
    ‖allKernelG g n m t‖≤8*|g| *boseMoment 1 t:=by
  have P:0<exp t-1:=sub_pos.mpr (one_lt_exp_iff.mpr T)
  have J(k:ℕ):|allJ (k+1) (g*t)|≤2*|g| *t:=by
    simpa [abs_mul,abs_of_pos T,mul_assoc] using allJ_small (k+1) (by omega) (g*t)
  unfold allKernelG boseMoment
  rw [Real.norm_eq_abs,abs_div,abs_of_pos P,pow_one,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ P.le
  calc
    _≤|jPrime n (g*t)*allJ (m+1) (g*t)|+|allJ (n+1) (g*t)*jPrime m (g*t)|:=abs_add_le _ _
    _≤2*(2*|g| *t)+(2*|g| *t)*2:=by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (jPrime_bound _ _) (J m) (abs_nonneg _) (by norm_num))
        (mul_le_mul (J n) (jPrime_bound _ _) (abs_nonneg _) (by positivity))
    _=_:=by ring

theorem kernelG_L1(g:ℝ)(n m:ℕ):Integrable (allKernelG g n m) (volume.restrict (Ioi 0)):=by
  apply ((bose_L1 1 (by decide)).const_mul (8*|g|)).mono'
  · exact (kernelG_meas g n m).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
    exact kernelG_bound g n m T

theorem actual_kernelG_jet(g:ℝ)(n m:ℕ){t:ℝ}(T:0<t):
    HasDerivAt (fun a=>allKernel a n m t) (allKernelG g n m t) g:=by
  have E:exp t-1≠0:=(sub_pos.mpr (one_lt_exp_iff.mpr T)).ne'
  have A:HasDerivAt (fun a:ℝ=>a*t) t g:=by simpa using (hasDerivAt_id g).mul_const t
  have J(k:ℕ):HasDerivAt (fun a=>allJ (k+1) (a*t)) (jPrime k (g*t)*t) g:=by
    have Q:HasDerivAt (allJ (k+1)) (jPrime k (g*t)) (g*t):=allJ_der_adjacent k (g*t)
    change HasDerivAt ((allJ (k+1)) ∘ (fun a:ℝ=>a*t)) (jPrime k (g*t)*t) g
    exact Q.comp g A
  unfold allKernel allKernelG
  convert ((J n).mul (J m)).div_const (t*(exp t-1)) using 1
  field_simp [T.ne',E]
  <;>ring

def coefficientGJet(g:ℝ)(n m:ℕ):ℝ:=
  2*(n+1)*(m+1)*cos (π*((m:ℝ)-n-1)/2)*
    (∫t in Ioi (0:ℝ),allKernelG g n m t)

theorem actual_coefficientG_jet(g:ℝ)(n m:ℕ):
    HasDerivAt (fun a=>allCoefficient a n m) (coefficientGJet g n m) g:=by
  let R:=|g|+1
  have H:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume.restrict (Ioi (0:ℝ))) (F:=fun a=>allKernel a n m)
    (F':=fun a=>allKernelG a n m) (bound:=fun t=>8*R*boseMoment 1 t)
    (Metric.ball_mem_nhds g (show (0:ℝ)<1 by norm_num))
    (Eventually.of_forall (fun x=>(allKernel_meas x n m).aestronglyMeasurable))
    (allKernel_L1 g n m) (kernelG_L1 g n m).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T
      intro x X
      have U:|x-g|<1:=by simpa [Metric.mem_ball,Real.dist_eq] using X
      have W:|x|≤|x-g|+|g|:=by simpa using abs_add_le (x-g) g
      have V:|x|≤R:=by unfold R;linarith
      exact (kernelG_bound x n m T).trans
        (mul_le_mul_of_nonneg_right (by linarith) (bose_nonneg 1 T)))
    ((bose_L1 1 (by decide)).const_mul (8*R))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t T;exact fun x _=>actual_kernelG_jet x n m T)
  exact H.2.const_mul _

theorem coefficientG_bound(g:ℝ)(n m:ℕ):
    |coefficientGJet g n m|≤16*|g| *((n:ℝ)+1)*((m:ℝ)+1)*zeta 2:=by
  have D:=norm_integral_le_of_norm_le ((bose_L1 1 (by decide)).const_mul (8*|g|))
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun t T=>kernelG_bound g n m T))
  rw [integral_const_mul,bose_eval 1 (by decide),Real.norm_eq_abs] at D
  norm_num at D
  unfold coefficientGJet
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity)]
  have C:=abs_cos_le_one (π*((m:ℝ)-n-1)/2)
  calc
    _≤ (2*((n:ℝ)+1)*((m:ℝ)+1))*1*(8*|g| *zeta 2):=
      mul_le_mul (mul_le_mul_of_nonneg_left C (by positivity)) D (abs_nonneg _) (by positivity)
    _=_:=by ring

#print axioms actual_coefficientG_jet
#print axioms coefficientG_bound
end AdS5CFT4.Perturbative.BES

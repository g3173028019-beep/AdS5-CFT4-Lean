import AdS5CFT4.Perturbative.BESCuspFiniteGSolutionContinuity
import AdS5CFT4.Perturbative.BESAllBesselDifferential

/-! Actual finite-coupling derivative of the physical even and odd
BES thermal kernels, from the independently derived all-order
ordinary Bessel derivative identities, not a weak Taylor expansion. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set Filter
open scoped Topology Interval
set_option backward.isDefEq.respectTransparency false

def mainMode(odd:Bool):ℝ→ℝ:=if odd then bessel1 else bessel0
def mainModeJet(odd:Bool)(x:ℝ):ℝ:=if odd then allJ 0 x-allJ 2 x else -2*allJ 1 x

theorem allJ0_actual(x:ℝ):allJ 0 x=bessel0 x:=by unfold allJ evenWave bessel0;norm_num

theorem actual_mode_jet(odd:Bool)(x:ℝ):HasDerivAt (mainMode odd) (mainModeJet odd x) x:=by
  have E:allJ 0=bessel0:=funext allJ0_actual
  have O:allJ 1=bessel1:=funext allJ_one
  cases odd
  · simpa only [mainMode,mainModeJet,Bool.false_eq_true,ite_false,E,neg_mul] using allJ0_der x
  · simpa only [mainMode,mainModeJet,ite_true,O,zero_add] using allJ_der_adjacent 0 x

theorem mode_cont(odd:Bool):Continuous (mainMode odd):=by
  cases odd
  · exact continuous_bessel0
  · exact continuous_bessel1

theorem modeJet_cont(odd:Bool):Continuous (mainModeJet odd):=by
  cases odd
  · exact (allJ_cont 1).const_mul (-2)
  · exact (allJ_cont 0).sub (allJ_cont 2)

theorem mode_bound(odd:Bool)(x:ℝ):|mainMode odd x|≤1:=by
  cases odd
  · exact bessel0_bound x
  · exact bessel1_bound x

theorem modeJet_bound(odd:Bool)(x:ℝ):|mainModeJet odd x|≤2:=by
  cases odd
  · change |-2*allJ 1 x|≤2
    rw [abs_mul,abs_neg,abs_of_pos (by norm_num:0<(2:ℝ))]
    linarith [allJ_raw_bound 1 x]
  · change |allJ 0 x-allJ 2 x|≤2
    exact (abs_sub _ _).trans (by linarith [allJ_raw_bound 0 x,allJ_raw_bound 2 x])

def mainIntegrand(odd:Bool)(t s g r:ℝ):ℝ:=r*mainMode odd (g*r*t)*mainMode odd (g*r*s)
def mainIntegrandJet(odd:Bool)(t s g r:ℝ):ℝ:=
  r*((r*t)*mainModeJet odd (g*r*t)*mainMode odd (g*r*s)+
      mainMode odd (g*r*t)*(r*s)*mainModeJet odd (g*r*s))
def mainPair(odd:Bool)(g t s:ℝ):ℝ:=∫r in (0:ℝ)..1,mainIntegrand odd t s g r
def mainPairJet(odd:Bool)(g t s:ℝ):ℝ:=∫r in (0:ℝ)..1,mainIntegrandJet odd t s g r

theorem mainPair_actual(odd:Bool)(g t s:ℝ):
    mainPair odd g t s=if odd then K1 g t s else K0 g t s:=by cases odd <;>rfl

theorem mainIntegrand_cont(odd:Bool)(t s g:ℝ):Continuous (mainIntegrand odd t s g):=
  (continuous_id.mul ((mode_cont odd).comp (by fun_prop))).mul ((mode_cont odd).comp (by fun_prop))

theorem mainIntegrandJet_cont(odd:Bool)(t s g:ℝ):Continuous (mainIntegrandJet odd t s g):=by
  unfold mainIntegrandJet
  apply continuous_id.mul
  exact (((continuous_id.mul continuous_const).mul ((modeJet_cont odd).comp (by fun_prop))).mul
    ((mode_cont odd).comp (by fun_prop))).add
      ((((mode_cont odd).comp (by fun_prop)).mul (continuous_id.mul continuous_const)).mul
        ((modeJet_cont odd).comp (by fun_prop)))

theorem actual_main_integrand_jet(odd:Bool)(t s g r:ℝ):
    HasDerivAt (fun a=>mainIntegrand odd t s a r) (mainIntegrandJet odd t s g r) g:=by
  have A:HasDerivAt (fun a:ℝ=>a*r*t) (r*t) g:=by convert ((hasDerivAt_id' g).mul_const r).mul_const t using 1 <;> (try funext a) <;> ring
  have B:HasDerivAt (fun a:ℝ=>a*r*s) (r*s) g:=by convert ((hasDerivAt_id' g).mul_const r).mul_const s using 1 <;> (try funext a) <;> ring
  have T:=((actual_mode_jet odd (g*r*t)).comp g A).mul ((actual_mode_jet odd (g*r*s)).comp g B)
  unfold mainIntegrand mainIntegrandJet
  convert T.const_mul r using 1
  · funext a
    change r*mainMode odd (a*r*t)*mainMode odd (a*r*s)=r*(mainMode odd (a*r*t)*mainMode odd (a*r*s))
    ring
  · simp only [Function.comp_apply]
    ring

theorem main_integrand_jet_bound(odd:Bool)(t s g r:ℝ)(R:r∈Icc 0 1):
    |mainIntegrandJet odd t s g r|≤2*(|t|+|s|):=by
  unfold mainIntegrandJet
  rw [abs_mul,abs_of_nonneg R.1]
  have A:|(r*t)*mainModeJet odd (g*r*t)*mainMode odd (g*r*s)|≤2*|t|:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg R.1]
    have T:r*|t|≤|t|:=mul_le_of_le_one_left (abs_nonneg _) R.2
    calc
      _≤(|t| *2)*1:=mul_le_mul (mul_le_mul T (modeJet_bound _ _) (abs_nonneg _) (abs_nonneg _)) (mode_bound _ _) (abs_nonneg _) (by positivity)
      _=_:=by ring
  have B:|mainMode odd (g*r*t)*(r*s)*mainModeJet odd (g*r*s)|≤2*|s|:=by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg R.1]
    have T:r*|s|≤|s|:=mul_le_of_le_one_left (abs_nonneg _) R.2
    calc
      _≤(1*|s|)*2:=mul_le_mul (mul_le_mul (mode_bound _ _) T (mul_nonneg R.1 (abs_nonneg _)) (by norm_num)) (modeJet_bound _ _) (abs_nonneg _) (by positivity)
      _=_:=by ring
  have H:=((abs_add_le _ _).trans (add_le_add A B))
  calc
    _≤r*(2*|t|+2*|s|):=mul_le_mul_of_nonneg_left H R.1
    _≤2*(|t|+|s|):=by nlinarith [mul_le_of_le_one_left (show 0≤2*|t|+2*|s| by positivity) R.2]

theorem actual_main_pair_jet(odd:Bool)(g t s:ℝ):
    HasDerivAt (fun a=>mainPair odd a t s) (mainPairJet odd g t s) g:=by
  unfold mainPair mainPairJet
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a:=0) (b:=1) (μ:=volume) (F:=mainIntegrand odd t s) (F':=mainIntegrandJet odd t s)
    (bound:=fun _=>2*(|t|+|s|)) univ_mem (.of_forall fun a=>(mainIntegrand_cont odd t s a).aestronglyMeasurable)
    ((mainIntegrand_cont odd t s g).intervalIntegrable _ _) (mainIntegrandJet_cont odd t s g).aestronglyMeasurable
    (by apply ae_of_all
        intro r R a _
        rw [Real.norm_eq_abs]
        exact main_integrand_jet_bound odd t s a r (by
          rw [uIoc_of_le (by norm_num)] at R
          exact Ioc_subset_Icc_self R))
    intervalIntegrable_const (ae_of_all _ fun r _ a _=>actual_main_integrand_jet odd t s a r)).2

theorem actual_main_pair_jet_bound(odd:Bool)(g t s:ℝ):|mainPairJet odd g t s|≤2*(|t|+|s|):=by
  unfold mainPairJet
  have H:=weighted_abs _ (mainIntegrandJet_cont odd t s g) 0 (2*(|t|+|s|))
    (fun r R=>by simpa only [pow_zero,mul_one] using main_integrand_jet_bound odd t s g r R)
  norm_num at H
  exact H

#print axioms actual_main_pair_jet
#print axioms actual_main_pair_jet_bound
end AdS5CFT4.Perturbative.BES.Cusp

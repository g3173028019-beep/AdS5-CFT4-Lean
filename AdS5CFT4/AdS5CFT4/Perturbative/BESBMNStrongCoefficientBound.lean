import AdS5CFT4.Perturbative.BESAllAFSStrong
import AdS5CFT4.Perturbative.BESAllBesselDifferential

/-! Actual charge-uniform strong-coupling coefficient majorant.
Combining the true order-independent |J_k(2x)|≤min(1,2|x|)
and the thermal factor ≤1 gives a common L¹ bound for every
coefficient after the physical variable x=g t substitution. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology
set_option backward.isDefEq.respectTransparency false

def strongCap(x:ℝ):ℝ:=if x≤1 then 4 else x^(-2:ℝ)
def strongCapMass:ℝ:=∫x in Ioi (0:ℝ),strongCap x

theorem strongCap_nonneg(x:ℝ):0≤strongCap x:=by
  unfold strongCap
  split
  · norm_num
  · rename_i H
    have T:0≤x:=by linarith [not_le.mp H]
    exact Real.rpow_nonneg T _

theorem strongCap_L1:IntegrableOn strongCap (Ioi (0:ℝ)):=by
  have A:IntegrableOn strongCap (Ioc (0:ℝ) 1):=by
    apply (integrable_const (μ:=volume.restrict (Ioc (0:ℝ) 1)) (4:ℝ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
    simp [strongCap,X.2]
  have B:IntegrableOn strongCap (Ioi (1:ℝ)):=by
    apply (integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) zero_lt_one).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    simp [strongCap,not_le.mpr (show 1<x from X)]
  have E:Ioc (0:ℝ) 1∪Ioi 1=Ioi 0:=by ext x;simp
  rw [←E]
  exact A.union B

theorem strongCapMass_nonneg:0≤strongCapMass:=integral_nonneg (fun x=>strongCap_nonneg x)

theorem classical_uniform_cap(n m:ℕ){x:ℝ}(X:0<x):‖allClassical n m x‖≤strongCap x:=by
  unfold allClassical strongCap
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (sq_nonneg x)]
  by_cases H:x≤1
  · rw [if_pos H]
    apply (div_le_iff₀ (sq_pos_of_pos X)).mpr
    have P:=mul_le_mul (allJ_small (n+1) (by omega) x) (allJ_small (m+1) (by omega) x) (abs_nonneg _) (by positivity)
    rw [abs_of_pos X] at P
    exact P.trans_eq (by ring)
  · rw [if_neg H,show x^(-2:ℝ)=1/x^2 by rw [Real.rpow_neg X.le,Real.rpow_two,one_div]]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul (allJ_raw_bound (n+1) x) (allJ_raw_bound (m+1) x) (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
      (sq_nonneg _)

theorem thermal_uniform_cap(n m:ℕ){g x:ℝ}(G:0<g)(X:0<x):‖allStrongDensity n m g x‖≤strongCap x:=by
  have C:=thermal_factor_bound (div_pos X G)
  unfold allStrongDensity
  rw [norm_mul,Real.norm_eq_abs (boseMoment 1 (x/g)),abs_of_nonneg C.1]
  exact (mul_le_of_le_one_right (norm_nonneg _) C.2).trans (classical_uniform_cap n m X)

theorem actual_strong_coeff_bound(n m:ℕ){g:ℝ}(G:0<g):
    |allCoefficient g n m/g|≤2*((n:ℝ)+1)*((m:ℝ)+1)*strongCapMass:=by
  have E:∀ᵐ x:ℝ ∂volume.restrict (Ioi 0),‖allStrongDensity n m g x‖≤strongCap x:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x X
    exact thermal_uniform_cap n m G X
  have B:=norm_integral_le_of_norm_le strongCap_L1 E
  rw [allCoefficient_change n m G,abs_mul]
  have A:|allPhase n m|≤2*((n:ℝ)+1)*((m:ℝ)+1):=by
    unfold allPhase
    rw [abs_mul,abs_of_nonneg (by positivity:0≤2*((n:ℝ)+1)*((m:ℝ)+1))]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  exact mul_le_mul A (by simpa [Real.norm_eq_abs,strongCapMass] using B) (abs_nonneg _) (by positivity)

#print axioms actual_strong_coeff_bound
end AdS5CFT4.Perturbative.BES

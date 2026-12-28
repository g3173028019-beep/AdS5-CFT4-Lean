import AdS5CFT4.Perturbative.BESArcsineDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Genuine all-order diagonal Weber–Schafheitlin period.
Use Bessel energy telescoping and actual Fourier decay, with
integrability proved from finite positive interval integrals,
not assumed at infinity. Scaling is J_n(2x), so dx/x is unchanged. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Set Filter MeasureTheory
open scoped Topology Interval

def squareD(n:ℕ)(x:ℝ):ℝ:=(allJ n x)^2/x
def energyPair(n:ℕ)(x:ℝ):ℝ:=(allJ n x)^2+(allJ (n+1) x)^2

theorem squareD_nonneg(n:ℕ)(x:ℝ)(X:0≤x):0≤squareD n x:=div_nonneg (sq_nonneg _) X

theorem squareD_local(n:ℕ)(N:0<n)(b:ℝ):IntegrableOn (squareD n) (Ioc 0 b):=by
  by_cases B:0≤b
  · have H:IntegrableOn (fun x:ℝ=>4*|x|) (Ioc 0 b):=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le B).mp ((show Continuous (fun x:ℝ=>4*|x|) by fun_prop).intervalIntegrable _ _)
    apply H.mono'
    · exact (((allJ_cont n).pow 2).measurable.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x X
      have P:0<x:=X.1
      rw [Real.norm_eq_abs,abs_of_nonneg (squareD_nonneg n x P.le),abs_of_pos P]
      unfold squareD
      apply (div_le_iff₀ P).mpr
      have E:=pow_le_pow_left₀ (abs_nonneg _) (allJ_small n N x) 2
      rw [sq_abs,abs_of_pos P] at E
      nlinarith only [E]
  · rw [Ioc_eq_empty (by linarith)]
    exact integrableOn_empty

theorem allJ_zero_positive(n:ℕ)(N:0<n):allJ n 0=0:=by
  have H:=allJ_small n N 0
  simpa using H

theorem allJ_zero_order:allJ 0 0=1:=by
  unfold allJ evenWave
  norm_num

theorem energyPair_cont(n:ℕ):Continuous (energyPair n):=
  ((allJ_cont n).pow 2).add ((allJ_cont (n+1)).pow 2)

theorem energyPair_zero(n:ℕ)(N:0<n):energyPair n 0=0:=by
  simp [energyPair,allJ_zero_positive n N,allJ_zero_positive (n+1) (by omega)]

theorem energyPair_zero0:energyPair 0 0=1:=by simp [energyPair,allJ_zero_order,allJ_zero_positive 1 (by decide)]

theorem energyPair_limit(n:ℕ):Tendsto (energyPair n) atTop (𝓝 0):=by
  unfold energyPair
  simpa using ((allJ_atTop_zero n).pow 2).add ((allJ_atTop_zero (n+1)).pow 2)

theorem energyPair0_jet(x:ℝ)(X:0<x):
    HasDerivAt (energyPair 0) (-2*squareD 1 x) x:=by
  have H:=((allJ0_der x).pow 2).add ((allJ_der_adjacent 0 x).pow 2)
  convert H using 1
  · rfl
  · unfold squareD
    field_simp [X.ne']
    have E:=allJ_order_rec 0 x
    norm_num at E
    linear_combination (-2*allJ 1 x)*E

theorem energyPair_pos_jet(n:ℕ)(x:ℝ)(X:0<x):
    HasDerivAt (energyPair (n+1))
      (2*(n+1:ℝ)*squareD (n+1) x-2*(n+2:ℝ)*squareD (n+2) x) x:=by
  have H:=((allJ_der_adjacent n x).pow 2).add ((allJ_der_adjacent (n+1) x).pow 2)
  convert H using 1
  · rfl
  · unfold squareD
    simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    field_simp [X.ne']
    have A:=allJ_order_rec n x
    have B:=allJ_order_rec (n+1) x
    push_cast at B
    linear_combination allJ (n+1) x*A-allJ (n+2) x*B

def squareCut(n:ℕ)(b:ℝ):ℝ:=∫x in 0..b,squareD n x

theorem squareCut0(b:ℝ)(B:0≤b):squareCut 1 b=(1-energyPair 0 b)/2:=by
  have I:= (intervalIntegrable_iff_integrableOn_Ioc_of_le B).mpr (squareD_local 1 (by decide) b)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le B (energyPair_cont 0).continuousOn
      (fun x X=>energyPair0_jet x X.1) (I.const_mul (-2:ℝ))
  rw [intervalIntegral.integral_const_mul,energyPair_zero0] at H
  unfold squareCut
  linarith

theorem squareCut_rec(n:ℕ)(b:ℝ)(B:0≤b):
    squareCut (n+2) b=(2*(n+1:ℝ)*squareCut (n+1) b-energyPair (n+1) b)/(2*(n+2:ℝ)):=by
  have I:= (intervalIntegrable_iff_integrableOn_Ioc_of_le B).mpr (squareD_local (n+1) (by omega) b)
  have J:= (intervalIntegrable_iff_integrableOn_Ioc_of_le B).mpr (squareD_local (n+2) (by omega) b)
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le B (energyPair_cont (n+1)).continuousOn
      (fun x X=>energyPair_pos_jet n x X.1)
      ((I.const_mul (2*(n+1:ℝ))).sub (J.const_mul (2*(n+2:ℝ))))
  rw [intervalIntegral.integral_sub (I.const_mul _) (J.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,energyPair_zero _ (by omega),sub_zero] at H
  unfold squareCut
  apply (eq_div_iff (by positivity:2*(n+2:ℝ)≠0)).mpr
  linarith

theorem squareCut_limit(n:ℕ):Tendsto (squareCut (n+1)) atTop (𝓝 (1/(2*(n+1:ℝ)))):=by
  induction n with
  | zero=>
    have H:=((energyPair_limit 0).const_sub 1).div_const 2
    apply (show Tendsto (fun b=> (1-energyPair 0 b)/2) atTop (𝓝 (1/(2*(0+1:ℝ)))) by simpa using H).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b B
    exact (squareCut0 b B).symm
  | succ n H=>
    have J:=(((H.const_mul (2*(n+1:ℝ))).sub (energyPair_limit (n+1))).div_const (2*(n+2:ℝ)))
    have E:2*(n+1:ℝ)*(1/(2*(n+1:ℝ)))-0=1:=by field_simp <;> ring
    rw [E] at J
    push_cast
    rw [show (n:ℝ)+1+1=n+2 by ring]
    apply J.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b B
    exact (squareCut_rec n b B).symm

theorem squareD_L1(n:ℕ):IntegrableOn (squareD (n+1)) (Ioi 0):=by
  apply integrableOn_Ioi_of_intervalIntegral_norm_tendsto (1/(2*(n+1:ℝ))) 0
    (fun b=>squareD_local _ (by omega) b) tendsto_id
  apply (squareCut_limit n).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b B
  unfold squareCut
  apply intervalIntegral.integral_congr_Ioo_of_le B
  intro x X
  change squareD (n+1) x=‖squareD (n+1) x‖
  rw [Real.norm_eq_abs,abs_of_nonneg (squareD_nonneg _ _ X.1.le)]

theorem square_period(n:ℕ):(∫ x in Ioi 0,squareD (n+1) x)=1/(2*(n+1:ℝ)):=by
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 (squareD_L1 n) tendsto_id) (squareCut_limit n)

#print axioms squareD_L1
#print axioms square_period
end AdS5CFT4.Perturbative.BES

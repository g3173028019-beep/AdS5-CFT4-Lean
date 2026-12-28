import AdS5CFT4.Localization.MagneticMassLogEnvelope
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! # Actual integrated minuscule mass Hessian, before the coupling limit
Two dominated differentiations of the full mass-relative perturbative
magnetic partition in the original product Gaussian measure. This
closes the earlier distinction between a measured local derivative
and a derivative of a measured logarithm. -/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassMeasure

def F{N:ℕ}(a:Fin N)(s m:ℝ)(x:cartan N):=
  weight a s x*exp (L a s x m)
def F1{N:ℕ}(a:Fin N)(s m:ℝ)(x:cartan N):=F a s m x*L1 a s x m
def F2{N:ℕ}(a:Fin N)(s m:ℝ)(x:cartan N):=F a s m x*((L1 a s x m)^2+L2 a s x m)
def Z{N:ℕ}(a:Fin N)(s m:ℝ):ℝ:=∫x,F a s m x ∂gaussianCartan N
def Z1{N:ℕ}(a:Fin N)(s m:ℝ):ℝ:=∫x,F1 a s m x ∂gaussianCartan N

theorem d0{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):
    HasDerivAt (fun z↦F a s z x) (F1 a s m x) m:=by
  apply ((L_first a s x m).exp.const_mul (weight a s x)).congr_deriv
  unfold F1 F;ring
theorem d1{N:ℕ}(a:Fin N)(s:ℝ)(x:cartan N)(m:ℝ):
    HasDerivAt (fun z↦F1 a s z x) (F2 a s m x) m:=by
  apply ((d0 a s x m).fun_mul (L_second a s x m)).congr_deriv
  unfold F1 F2;ring

theorem m0{N:ℕ}(a:Fin N)(s m:ℝ):Measurable (F a s m):=
  (weight_continuous a s).measurable.mul (L_meas a s m).exp
theorem m1{N:ℕ}(a:Fin N)(s m:ℝ):Measurable (F1 a s m):=
  (m0 a s m).mul (L1_meas a s m)
theorem m2{N:ℕ}(a:Fin N)(s m:ℝ):Measurable (F2 a s m):=
  (m0 a s m).mul (((L1_meas a s m).pow_const 2).add (L2_meas a s m))

theorem envelope_all{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1)(x:cartan N){m:ℝ}(M:|m|≤1):
    ‖F a s m x‖≤dom a x ∧ ‖F1 a s m x‖≤dom a x ∧ ‖F2 a s m x‖≤dom a x:=by
  let A:=exp (logEnv a x)
  let B:=envelope a x
  have E:=logEnv_pos a x
  have O:1≤A:=by unfold A;simpa using Real.exp_le_exp.mpr E.le
  have Q:logEnv a x≤A:=by unfold A;linarith [Real.add_one_le_exp (logEnv a x)]
  have Bn:0≤B:=by unfold B envelope;have P:=radius_one x;positivity
  have P0:0≤F a s m x:=mul_nonneg (weight_nonneg a s x) (exp_pos _).le
  have A0:|F a s m x|≤B*A:=by
    rw [abs_of_nonneg P0]
    apply mul_le_mul (weight_bound a H x) _ (exp_pos _).le Bn
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (L_bound a H x M))
  have A1:|L1 a s x m|≤A:=(L1_bound a H x M).trans Q
  have A2:|L2 a s x m|≤A:=(L2_bound a H x M).trans Q
  have AA:A≤A^2:=by nlinarith [mul_nonneg (sub_nonneg.mpr O) (le_trans zero_le_one O)]
  have AAA:A^2≤A^3:=by nlinarith only [mul_nonneg (sub_nonneg.mpr O) (sq_nonneg A)]
  have K:dom a x=2*A^3*B:=by
    unfold dom A B; rw [show 3*logEnv a x=(3:ℕ)*logEnv a x by norm_num,Real.exp_natCast_mul]
  rw [K];simp only [Real.norm_eq_abs,F1,F2,abs_mul]
  refine ⟨A0.trans ?_,(mul_le_mul A0 A1 (abs_nonneg _) (by positivity)).trans ?_,?_⟩
  · nlinarith only [mul_nonneg Bn (sub_nonneg.mpr (AA.trans AAA)),mul_nonneg Bn (show 0≤A^3 by positivity)]
  · nlinarith only [mul_nonneg Bn (sub_nonneg.mpr AAA),mul_nonneg Bn (show 0≤A^3 by positivity)]
  · have T:= (abs_add_le ((L1 a s x m)^2) (L2 a s x m)).trans
      (add_le_add (by simpa only [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) A1 2) A2)
    apply (mul_le_mul A0 T (abs_nonneg _) (by positivity)).trans
    nlinarith only [mul_nonneg (show 0≤B*A by positivity) (sub_nonneg.mpr AA)]

theorem dZ{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1){m:ℝ}(M:m∈Ioo (-1:ℝ) 1):
    HasDerivAt (Z a s) (Z1 a s m) m:=by
  have J:=dom_int a
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds M.1 M.2)
    (Eventually.of_forall (fun z↦(m0 a s z).aestronglyMeasurable))
    (J.mono' (m0 a s m).aestronglyMeasurable (Eventually.of_forall (fun x↦(envelope_all a H x
      (abs_le.mpr (Ioo_subset_Icc_self M))).1)))
    (m1 a s m).aestronglyMeasurable
    (Eventually.of_forall (fun x z hz↦(envelope_all a H x (abs_le.mpr hz)).2.1))
    J (Eventually.of_forall (fun x z _↦d0 a s x z))).2

theorem integral_d1{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1):
    HasDerivAt (Z1 a s) (numerator a s) 0:=by
  have J:=dom_int a
  have M:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (Icc_mem_nhds M.1 M.2)
    (Eventually.of_forall (fun z↦(m1 a s z).aestronglyMeasurable))
    (J.mono' (m1 a s 0).aestronglyMeasurable (Eventually.of_forall (fun x↦(envelope_all a H x
      (abs_le.mpr (Ioo_subset_Icc_self M))).2.1)))
    (m2 a s 0).aestronglyMeasurable
    (Eventually.of_forall (fun x z hz↦(envelope_all a H x (abs_le.mpr hz)).2.2))
    J (Eventually.of_forall (fun x z _↦d1 a s x z))).2
  change HasDerivAt (fun m:ℝ↦∫x,F1 a s m x ∂gaussianCartan N) (numerator a s) 0
  simpa [F2,F,L_zero,L1_zero,L2_zero,numerator] using D

@[simp] theorem Z_zero{N:ℕ}(a:Fin N)(s:ℝ):Z a s 0=denominator a s:=by simp [Z,F,denominator]
@[simp] theorem Z1_zero{N:ℕ}(a:Fin N)(s:ℝ):Z1 a s 0=0:=by simp [Z1,F1]

theorem actual_log_hessian{N:ℕ}(a:Fin N){s:ℝ}(H:|s|≤1):
    deriv (deriv (fun m↦log (Z a s m))) 0=measured a s:=by
  have M:(0:ℝ)∈Ioo (-1:ℝ) 1:=by norm_num
  have D:=dZ a H M
  have P:Z a s 0≠0:=by rw [Z_zero];exact (denominator_pos a H).ne'
  have E:deriv (fun m↦log (Z a s m))=ᶠ[𝓝 0](fun m↦Z1 a s m/Z a s m):=by
    filter_upwards [Ioo_mem_nhds M.1 M.2,D.continuousAt.eventually_ne P] with m A B
    exact ((dZ a H A).log B).deriv
  rw [E.deriv_eq,((integral_d1 a H).fun_div D P).deriv,Z1_zero,Z_zero,measured]
  have A:denominator a s≠0:=by rwa [Z_zero] at P
  field_simp <;> ring

theorem true_weak_hessian{N:ℕ}(a:Fin N):
    Tendsto (fun s:ℝ↦deriv (deriv (fun m↦log (Z a s m))) 0) (𝓝 0) (𝓝 (C a)):=by
  apply (measured_weak a).congr'
  filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with s H
  exact (actual_log_hessian a (abs_le.mpr H)).symm

#print axioms actual_log_hessian
#print axioms true_weak_hessian
end AdS5CFT4.Localization.MagneticMassMeasure

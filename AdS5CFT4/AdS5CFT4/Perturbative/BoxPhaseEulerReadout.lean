import AdS5CFT4.Perturbative.BoxPhaseRegulatorJet

/-! The actual selected E.6 Euler hypergeometric difference in
1410.8485. For a=-epsilon>0 use the positive Euler representative
of 2F1(1,a;1+a;−y/(1−y)). The one-subtracted profile removes
the raw y endpoint pole. Its ζ₂ and ζ₃ coefficients follow from
the actual regular kernel moments above, not the cited expansion.
The normalization of the Feynman phase-space chart is an input. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BoxPhase
open Real Set Filter MeasureTheory
open scoped Topology Interval
open TwistTwo (Z)

def hyperDensity (a y t:ℝ):ℝ:=t^(a-1)/(1+(y/(1-y))*t)
def hyperEuler (a y:ℝ):ℝ:=a*∫t,hyperDensity a y t ∂μ
def beta (a y:ℝ):ℝ:=y^(a-1)*(1-y)^a
def selected (a:ℝ):ℝ:=∫y,beta a y*(hyperEuler a y-1) ∂μ

theorem real_power_mass {a:ℝ} (A:0<a) :
    (∫t:ℝ,t^(a-1) ∂μ)=1/a:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1<a-1)),show a-1+1=a by ring,
    zero_rpow A.ne',one_rpow,sub_zero]

theorem real_power_L1 {a:ℝ} (A:0<a) :
    Integrable (fun t:ℝ=>t^(a-1)) μ:=by
  apply Integrable.of_integral_ne_zero
  rw [real_power_mass A]
  exact one_div_ne_zero A.ne'

theorem hyper_L1 {a y:ℝ} (A:0<a) (Y:y∈Ioo 0 1) :
    Integrable (hyperDensity a y) μ:=by
  have P:0<y:=Y.1
  have Q:0<1-y:=sub_pos.mpr Y.2
  apply (real_power_L1 A).mono'
  · exact (show Measurable (hyperDensity a y) from by unfold hyperDensity;fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have T:0<t:=ht.1
    have D:1≤1+y/(1-y)*t:=le_add_of_nonneg_right (mul_nonneg (div_nonneg P.le Q.le) T.le)
    unfold hyperDensity
    rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg T.le _) (by linarith))]
    exact div_le_self (Real.rpow_nonneg T.le _) D

theorem hyper_sub_inner {a y:ℝ} (A:0<a) (Y:y∈Ioo 0 1) :
    hyperEuler a y-1=a*(∫ t,hyperDensity a y t-t^(a-1) ∂μ):=by
  unfold hyperEuler
  rw [integral_sub (hyper_L1 A Y) (real_power_L1 A),real_power_mass A]
  field_simp [A.ne'] <;>ring

theorem weighted_inner {a y t:ℝ} (A:0<a) (Y:y∈Ioo 0 1) (T:t∈Ioo 0 1):
    beta a y*(hyperDensity a y t-t^(a-1))= -profile a (y,1-t):=by
  have Y0:0<y:=Y.1
  have B0:0<1-y:=sub_pos.mpr Y.2
  have T0:0<t:=T.1
  have E:1+y/(1-y)*t≠0:=by positivity
  have D:0<1-y+y*t:=by positivity
  have pow1 {z:ℝ} (Z:0<z):z^(a-1)*z=z^a:=by
    calc
      z^(a-1)*z = z^(a-1)*z^(1:ℝ) := by rw [Real.rpow_one]
      _ = z^(a-1+1) := (Real.rpow_add Z _ _).symm
      _ = z^a := by rw [sub_add_cancel]
  unfold beta hyperDensity profile W K
  simp only [Prod.fst,Prod.snd,sub_sub_cancel, mul_add,exp_add]
  rw [show a*log y=log y*a by ring,show a*log (1-y)=log (1-y)*a by ring,
    show a*log t=log t*a by ring,
    ←Real.rpow_def_of_pos Y0,←Real.rpow_def_of_pos B0,←Real.rpow_def_of_pos T0,
    ←pow1 Y0,←pow1 T0]
  rw [show 1-y*(1-t)=1-y+y*t by ring]
  field_simp [B0.ne',D.ne',E] <;>ring

theorem selected_exact {a:ℝ} (A:0<a):selected a= -a*remainder a:=by
  have B (y:ℝ) (Y:y∈Ioo 0 1):
      beta a y*(hyperEuler a y-1)= -a*∫ z,profile a (y,z) ∂μ:=by
    rw [hyper_sub_inner A Y,←mul_assoc,mul_comm (beta a y) a,mul_assoc,←integral_const_mul]
    have E:(∫ t,beta a y*(hyperDensity a y t-t^(a-1)) ∂μ)=
      -(∫ t,profile a (y,1-t) ∂μ):=by
      rw [←integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact weighted_inner A Y ht
    rw [E,mul_neg,neg_mul]
    have H:(∫ t,profile a (y,1-t) ∂μ)=∫z,profile a (y,z) ∂μ:=by
      rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,
        ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one]
      simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
        (a:=0) (b:=1) (fun z=>profile a (y,z)) 1
    rw [H]
  unfold selected remainder
  have E:(fun y=>beta a y*(hyperEuler a y-1))=ᵐ[μ]fun y=> -a*∫z,profile a (y,z) ∂μ:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact B y hy
  rw [integral_congr_ae E,integral_const_mul,integral_prod _ (profile_L1 A.le)]

theorem selected_finite_readout :
    Tendsto (fun a=>(selected a+a*Z 2)/a^2) (𝓝[>] 0) (𝓝 (5*Z 3)):=by
  have T:=actual_remainder_jet.const_mul (-1)
  rw [show (-1:ℝ)*(-5*Z 3)=5*Z 3 by ring] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have A:0<a:=ha
  rw [selected_exact A]
  field_simp [A.ne'] <;>ring

#print axioms selected_exact
#print axioms selected_finite_readout
end AdS5CFT4.Perturbative.BoxPhase

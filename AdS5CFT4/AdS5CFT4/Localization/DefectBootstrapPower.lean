import AdS5CFT4.Localization.DefectBootstrapMeasure
/-! Closed positive lower envelopes for each actual integrated long
block. These bounds display the singular dependence on Δ−1 explicitly
and are usable without a numerical hypergeometric integral. -/
noncomputable section
open Real MeasureTheory Set
namespace AdS5CFT4.Localization.DefectBootstrap

def low(a x:ℝ):ℝ:=x^(a-1)*(1-2*x)
theorem low_int{a:ℝ}(A:0<a):Integrable (low a) μ:=by
  have V:IntervalIntegrable (fun x:ℝ↦x^(a-1)) volume 0 (1/2):=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have W:IntervalIntegrable (fun x:ℝ↦x^a) volume 0 (1/2):=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have I:IntervalIntegrable (fun x↦x^(a-1)-2*x^a) volume 0 (1/2):=V.sub (W.const_mul 2)
  have M:Integrable (fun x↦x^(a-1)-2*x^a) μ:=by
    have J:IntegrableOn (fun x:ℝ↦x^(a-1)-2*x^a) (Ioc 0 (1/2)):=I.1
    exact J.mono_set (Ioo_subset_Ioc_self)
  apply M.congr
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  unfold low
  rw [show a=a-1+1 by ring,Real.rpow_add X.1,Real.rpow_one]
  ring

theorem low_exact{a:ℝ}(A:0<a):
    (∫x,low a x ∂μ)=(1/2:ℝ)^a/(a*(a+1)):=by
  have V:IntervalIntegrable (fun x:ℝ↦x^(a-1)) volume 0 (1/2):=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have W:IntervalIntegrable (fun x:ℝ↦x^a) volume 0 (1/2):=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have H:(∫x,low a x ∂μ)=∫x in (0:ℝ)..1/2,x^(a-1)-2*x^a:=by
    rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ) ≤ 1/2)]
    change (∫x in half,low a x)=_
    unfold half
    rw [←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x X
    dsimp only []
    unfold low
    rw [show a=a-1+1 by ring,Real.rpow_add X.1,Real.rpow_one]
    ring
  rw [H,intervalIntegral.integral_sub V (W.const_mul _),intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith:-1<a-1)),integral_rpow (Or.inl (by linarith:-1<a)),
      show a-1+1=a by ring,zero_rpow A.ne',zero_rpow (show a+1≠0 by linarith),
      Real.rpow_add (by norm_num:0<(1/2:ℝ)),Real.rpow_one]
  field_simp [A.ne',show a+1≠0 by linarith] <;>ring

theorem I2_lower{Δ:ℝ}(D:1<Δ):
    (1/2:ℝ)^Δ/((Δ-1)*Δ*(Δ+1)) ≤ I2 Δ:=by
  have A:0<Δ:=by linarith
  have N:0<Δ-1:=by linarith
  have E:(∫x,low Δ x/(Δ-1) ∂μ)=(1/2:ℝ)^Δ/((Δ-1)*Δ*(Δ+1)):=by
    rw [integral_div,low_exact A];field_simp [A.ne',N.ne',show Δ+1≠0 by linarith] <;>ring
  rw [←E,I2]
  apply integral_mono_ae ((low_int A).div_const _) (K2_int D)
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  rw [K2_actual X.1]
  unfold low
  have W:= (H_half_bounds D X.1.le X.2.le).1
  have P:0 ≤ (1-2*x)/(Δ-1)*x^(Δ-1):=by
    have E:0<1-2*x:=by linarith [X.2]
    exact mul_nonneg (div_nonneg E.le N.le) (Real.rpow_nonneg X.1.le _)
  calc
    _=(1-2*x)/(Δ-1)*x^(Δ-1)*1:=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left W P

theorem weight_inv{x:ℝ}(X:0<x)(Y:x<1/2):1/x<weight x:=by
  have P:0<1-x:=by linarith
  unfold weight
  apply (div_lt_div_iff₀ X (mul_pos X P)).2
  nlinarith [pow_pos X 3]

theorem I1_lower{Δ:ℝ}(D:1<Δ):
     (1/2:ℝ)^(Δ-1)/((Δ-1)^2*Δ) ≤  -I1 Δ:=by
  have N:0<Δ-1:=by linarith
  have E:(∫x,low (Δ-1) x/(Δ-1) ∂μ)=(1/2:ℝ)^(Δ-1)/((Δ-1)^2*Δ):=by
    rw [integral_div,low_exact N,show Δ-1+1=Δ by ring];field_simp [N.ne',show Δ≠0 by linarith] <;>ring
  rw [←E,I1,←integral_neg]
  apply integral_mono_ae ((low_int N).div_const _) (K1_int D).neg
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  change low (Δ-1) x/(Δ-1) ≤ -K1 Δ x
  rw [K1_weight X.1 (by linarith [X.2]),neg_mul,neg_neg,K2_actual X.1]
  have W:= (H_half_bounds D X.1.le X.2.le).1
  have A:0 ≤ (1-2*x)/(Δ-1)*x^(Δ-1):=by
    have E:0<1-2*x:=by linarith [X.2]
    exact mul_nonneg (div_nonneg E.le N.le) (Real.rpow_nonneg X.1.le _)
  have B:(1-2*x)/(Δ-1)*x^(Δ-1) ≤ (1-2*x)/(Δ-1)*x^(Δ-1)*H Δ x:=by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left W A
  calc
    _=(1/x)*((1-2*x)/(Δ-1)*x^(Δ-1)):=by
      unfold low
      rw [show Δ-1-1=Δ-2 by ring]
      have G:x^(Δ-1)=x^(Δ-2)*x:=by rw [show Δ-1=(Δ-2)+1 by ring,Real.rpow_add X.1,Real.rpow_one]
      rw [G]
      field_simp [X.1.ne'] <;>ring
    _ ≤ _:=mul_le_mul (weight_inv X.1 X.2).le B A (by linarith [weight_strict X.1 X.2])

#print axioms low_exact
#print axioms I2_lower
#print axioms I1_lower
end AdS5CFT4.Localization.DefectBootstrap

import AdS5CFT4.Localization.DefectBootstrapPower
/-! The two actual integrated block kernels are bounded in norm by
the original separated block at the physical crossing midpoint.
This lets ordinary positive OPE convergence, with a fixed gap above
unitarity, control integration without a separate spectral hypothesis. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace AdS5CFT4.Localization.DefectBootstrap

def mid(Δ:ℝ):ℝ:= -long Δ (1/2)

lemma mid_pos{Δ:ℝ}(D:1<Δ):0 < mid Δ:=neg_pos.mpr (long_negative D (by norm_num) le_rfl)

lemma mid_exact{Δ:ℝ}:
    mid Δ=(1/2:ℝ)^(Δ+1)*H Δ (1/2)/(Δ-1):=by unfold mid long;ring

theorem midpoint_I2_bound{Δ:ℝ}(D:1<Δ):
    I2 Δ≤(2/(Δ*(Δ+1)))*mid Δ:=by
  have P:0<Δ:=by linarith
  have Q:0<Δ-1:=by linarith
  have C: I2 Δ ≤ (H Δ (1/2)/(Δ-1))*(∫x,low Δ x ∂μ):=by
    rw [I2,←integral_const_mul]
    apply integral_mono_ae (K2_int D) ((low_int P).const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    have HH:=H_half_bounds D X.1.le X.2.le
    have A:0≤(1-2*x)/(Δ-1)*x^(Δ-1):=by
      have T:0<1-2*x:=by linarith [X.2]
      exact mul_nonneg (div_nonneg T.le Q.le) (rpow_nonneg X.1.le _)
    rw [K2_actual X.1]
    have R:=mul_le_mul_of_nonneg_left HH.2 A
    exact R.trans_eq (by unfold low;ring)
  rw [low_exact P] at C
  rw [mid_exact]
  have E:(1/2:ℝ)^(Δ+1)=((1/2:ℝ)^Δ)*(1/2):=by rw [rpow_add (by norm_num:0<(1/2:ℝ)),rpow_one]
  rw [E]
  exact C.trans_eq (by ring)

theorem midpoint_I1_bound{Δ:ℝ}(D:1<Δ):
    -I1 Δ≤(8/((Δ-1)*Δ))*mid Δ:=by
  have P:0<Δ:=by linarith
  have Q:0<Δ-1:=by linarith
  have C: -I1 Δ ≤ (2*H Δ (1/2)/(Δ-1))*(∫x,low (Δ-1) x ∂μ):=by
    rw [I1,←integral_neg,←integral_const_mul]
    apply integral_mono_ae (K1_int D).neg ((low_int Q).const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    have HH:=H_half_bounds D X.1.le X.2.le
    have A:0≤(1-2*x)/(Δ-1)*x^(Δ-1):=by
      have T:0<1-2*x:=by linarith [X.2]
      exact mul_nonneg (div_nonneg T.le Q.le) (rpow_nonneg X.1.le _)
    have B:=mul_le_mul_of_nonneg_left HH.2 A
    change -K1 Δ x ≤ _
    rw [K1_weight X.1 (by linarith [X.2]),neg_mul,neg_neg,K2_actual X.1]
    have E:0≤weight x:=by linarith [weight_strict X.1 X.2]
    calc
      _≤(2/x)*((1-2*x)/(Δ-1)*x^(Δ-1)*H Δ (1/2)):=by
          apply mul_le_mul (weight_upper X.1 X.2.le) B (mul_nonneg A (zero_le_one.trans HH.1)) (div_nonneg (by norm_num) X.1.le)
      _=_:=by
        unfold low
        rw [show Δ-1-1=Δ-2 by ring,show Δ-1=Δ-2+1 by ring,rpow_add X.1,rpow_one]
        field_simp [X.1.ne']
        <;>ring
  rw [low_exact Q] at C
  rw [mid_exact]
  have E:(1/2:ℝ)^(Δ+1)=((1/2:ℝ)^(Δ-1))*(1/2)^2:=by
    rw [show Δ+1=Δ-1+2 by ring,rpow_add (by norm_num:0<(1/2:ℝ)),rpow_two]
  rw [E]
  exact C.trans_eq (by ring)

#print axioms midpoint_I2_bound
#print axioms midpoint_I1_bound
end AdS5CFT4.Localization.DefectBootstrap

import AdS5CFT4.Perturbative.SphereFixedAngleRationalRay
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Fixed-t physical Regge kinematics: t=-b with b>0 fixed and s→∞,
u=-(s-b). The positive Beta integral B(b,s-b), not the original
divergent sphere area integral, is rescaled to x=st. Its exact
integral is s^b B(b,s-b); the actual integrand has a uniform
Gamma-type integrable majorant and a genuine pointwise limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge
open Real Set MeasureTheory Filter
open scoped Topology
abbrev ν:Measure ℝ:=volume.restrict (Ioi 0)

def reggeBeta (b s:ℝ):ℝ:=∫ x in Ioo (0:ℝ) 1,x^(b-1)*(1-x)^(s-b-1)
def scaledKernel (b s:ℝ)(x:ℝ):ℝ:=
  (Ioo (0:ℝ) s).indicator (fun x=>x^(b-1)*(1-x/s)^(s-b-1)) x

theorem reggeBeta_gamma {b s:ℝ}(hb:0<b)(hs:b<s):
    reggeBeta b s=Gamma b*Gamma (s-b)/Gamma s:=by
  unfold reggeBeta
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have J:=AdS5CFT4.Protected.Witten.Contact.beta_integral hb (sub_pos.mpr hs)
  rw [show b+(s-b)=s by ring] at J
  exact J

theorem reggeBeta_pos {b s:ℝ}(hb:0<b)(hs:b<s):0<reggeBeta b s:=by
  rw [reggeBeta_gamma hb hs]
  exact div_pos (mul_pos (Gamma_pos_of_pos hb) (Gamma_pos_of_pos (sub_pos.mpr hs))) (Gamma_pos_of_pos (hb.trans hs))

theorem scaledKernel_meas (b s:ℝ):Measurable (scaledKernel b s):=by
  let F:=fun x:ℝ=>exp (log x*(b-1))*exp (log (1-x/s)*(s-b-1))
  have Mf:Measurable F:=by
    unfold F
    exact (Real.measurable_log.mul measurable_const).exp.mul
      ((Real.measurable_log.comp (measurable_const.sub (measurable_id.div_const s))).mul measurable_const).exp
  have E:scaledKernel b s=(Ioo 0 s).indicator F:=by
    funext x
    unfold scaledKernel
    by_cases h:x∈Ioo (0:ℝ) s
    · rw [indicator_of_mem h,indicator_of_mem h]
      have hs:0<s:=h.1.trans h.2
      rw [rpow_def_of_pos h.1,rpow_def_of_pos (sub_pos.mpr ((div_lt_one hs).2 h.2))]
    · rw [indicator_of_notMem h,indicator_of_notMem h]
  rw [E]
  exact Mf.indicator measurableSet_Ioo

theorem scaled_mass {b s:ℝ}(hs:0<s):
    (∫x,scaledKernel b s x ∂ν)=s^b*reggeBeta b s:=by
  unfold scaledKernel
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self,
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hs.le,
    ←show s • (∫ x in (0:ℝ)..1,(s*x)^(b-1)*(1-s*x/s)^(s-b-1))=
      ∫ x in (0:ℝ)..s,x^(b-1)*(1-x/s)^(s-b-1) by
        simpa only [mul_zero,mul_one] using
          (intervalIntegral.smul_integral_comp_mul_left
            (a:=(0:ℝ)) (b:=1) (fun x:ℝ=>x^(b-1)*(1-x/s)^(s-b-1)) s)]
  have E:(∫x in (0:ℝ)..1,(s*x)^(b-1)*(1-s*x/s)^(s-b-1))=
    ∫x in (0:ℝ)..1,s^(b-1)*(x^(b-1)*(1-x)^(s-b-1)):=by
    apply intervalIntegral.integral_congr
    intro x hx
    have X:0≤x:=by rw [uIcc_of_le zero_le_one] at hx;exact hx.1
    change (s*x)^(b-1)*(1-s*x/s)^(s-b-1)=s^(b-1)*(x^(b-1)*(1-x)^(s-b-1))
    rw [mul_rpow hs.le X,mul_div_cancel_left₀ _ hs.ne',mul_assoc]
  rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo,←reggeBeta,smul_eq_mul,←mul_assoc]
  congr 1
  calc
    _=s^(1:ℝ)*s^(b-1):=by rw [rpow_one]
    _=s^((1:ℝ)+(b-1)):=by rw [rpow_add hs]
    _=_:=by congr 1;ring

theorem regge_point_limit (b:ℝ){x:ℝ}(hx:0<x):
    Tendsto (fun s:ℝ=>scaledKernel b s x) atTop (𝓝 (x^(b-1)*exp (-x))) := by
  have A:Tendsto (fun s:ℝ=>s*log (1-x/s)) atTop (𝓝 (-x)):=by
    simpa [neg_div,←sub_eq_add_neg] using Real.tendsto_mul_log_one_add_div_atTop (-x)
  have B:Tendsto (fun s:ℝ=>log (1-x/s)) atTop (𝓝 0):=by
    have C:Tendsto (fun s:ℝ=>1-x/s) atTop (𝓝 1):=by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.const_mul x)
    simpa only [log_one,Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp C
  have D:Tendsto (fun s:ℝ=>(s-b-1)*log (1-x/s)) atTop (𝓝 (-x)):=by
    have L:=A.sub (B.const_mul (b+1))
    apply (show Tendsto (fun s:ℝ=>s*log (1-x/s)-(b+1)*log (1-x/s)) atTop (𝓝 (-x)) from by simpa using L).congr
    intro s;ring
  apply (show Tendsto (fun s:ℝ=>x^(b-1)*exp ((s-b-1)*log (1-x/s))) atTop
    (𝓝 (x^(b-1)*exp (-x))) from (continuous_exp.continuousAt.tendsto.comp D).const_mul _).congr'
  filter_upwards [eventually_gt_atTop x] with s h
  have hs:0<s:=hx.trans h
  rw [scaledKernel,indicator_of_mem (show x∈Ioo 0 s from ⟨hx,h⟩),
    rpow_def_of_pos (sub_pos.mpr ((div_lt_one hs).2 h))]
  ring

theorem regge_bound {b s x:ℝ}(hb:0<b)(hs:2*(b+1)≤s)(hx:0<x):
    ‖scaledKernel b s x‖≤x^(b-1)*exp (-x/2):=by
  have sp:0<s:=by linarith
  by_cases h:x<s
  · rw [scaledKernel,indicator_of_mem (show x∈Ioo 0 s from ⟨hx,h⟩)]
    have P:0<1-x/s:=sub_pos.mpr ((div_lt_one sp).2 h)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (rpow_nonneg P.le _)),
      rpow_def_of_pos P]
    apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hx.le _)
    apply exp_le_exp.mpr
    have A:log (1-x/s)≤ -x/s:=by
      calc
        _≤ (1-x/s)-1:=log_le_sub_one_of_pos P
        _=_:=by ring
    have B:log (1-x/s)*(s-b-1)≤(-x/s)*(s-b-1):=mul_le_mul_of_nonneg_right A (by linarith)
    have C:(-x/s)*(s-b-1)≤ -x/2:=by
      have K:s/2≤s-b-1:=by linarith
      have M:=mul_le_mul_of_nonpos_left K (div_nonpos_of_nonpos_of_nonneg (show -x≤0 by linarith) sp.le)
      have J:(-x/s)*(s/2)= -x/2:=by field_simp [sp.ne']
      rwa [J] at M
    exact B.trans C
  · rw [scaledKernel,indicator_of_notMem (show x∉Ioo (0:ℝ) s by intro H;exact h H.2),norm_zero]
    positivity

theorem bound_integrable {b:ℝ}(hb:0<b):Integrable (fun x:ℝ=>x^(b-1)*exp (-x/2)) ν:=by
  have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=b-1) (p:=1) (b:=1/2)
    (by linarith) zero_lt_one (by norm_num)
  simpa [IntegrableOn,Real.rpow_one,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc,neg_mul] using H

theorem regge_scaled_limit {b:ℝ}(hb:0<b):
    Tendsto (fun s:ℝ=>s^b*reggeBeta b s) atTop (𝓝 (Gamma b)):=by
  rw [Real.Gamma_eq_integral hb]
  have G:Tendsto (fun s:ℝ=>∫ x,scaledKernel b s x ∂ν) atTop
    (𝓝 (∫ x,exp (-x)*x^(b-1) ∂ν)):=by
    apply tendsto_integral_filter_of_dominated_convergence (fun x:ℝ=>x^(b-1)*exp (-x/2))
    · exact Eventually.of_forall fun s=>(scaledKernel_meas b s).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (2*(b+1))] with s hs
      exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx=>regge_bound hb hs hx
    · exact bound_integrable hb
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      simpa only [mul_comm] using regge_point_limit b hx
  apply G.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact scaled_mass hs

#print axioms reggeBeta_gamma
#print axioms scaled_mass
#print axioms regge_point_limit
#print axioms regge_bound
#print axioms regge_scaled_limit
end AdS5CFT4.Perturbative.Regge

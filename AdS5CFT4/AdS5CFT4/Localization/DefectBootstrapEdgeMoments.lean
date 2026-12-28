import AdS5CFT4.Localization.DefectBootstrapThreshold
/-! Exact edge moments of the true half-interval kernel. The factor
(1−2x)^2 in w−3 is important: a cruder 1/x upper bound does not
resolve the limiting ray of the spectral cone at large dimension. -/
noncomputable section
open Real Set MeasureTheory Filter
namespace AdS5CFT4.Localization.DefectBootstrap

def edge3(a x:ℝ):ℝ:=x^(a-2)*(1-2*x)^3

lemma edge3_expand {a x:ℝ}(X:0<x):
    edge3 a x=x^(a-2)-6*x^(a-1)+12*x^a-8*x^(a+1):=by
  have E1:x^(a-1)=x^(a-2)*x:=by
    rw [show a-1=a-2+1 by ring,rpow_add X,rpow_one]
  have E2:x^a=x^(a-2)*x^2:=by
    rw [←rpow_natCast x 2,←rpow_add X]
    congr 1;push_cast;ring
  have E3:x^(a+1)=x^(a-2)*x^3:=by
    rw [←rpow_natCast x 3,←rpow_add X]
    congr 1;push_cast;ring
  rw [edge3,E1,E2,E3]
  ring

lemma rpow_half_integrable {a:ℝ}(A:-1<a):Integrable (fun x:ℝ=>x^a) μ:=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ) < 1/2 by norm_num)).mpr A

lemma edge3_int{a:ℝ}(A:1<a):Integrable (edge3 a) μ:=by
  have F:=rpow_half_integrable (show -1<a-2 by linarith)
  have G:=(rpow_half_integrable (show -1<a-1 by linarith)).const_mul 6
  have H:=(rpow_half_integrable (show -1<a by linarith)).const_mul 12
  have J:=(rpow_half_integrable (show -1<a+1 by linarith)).const_mul 8
  apply (((F.sub G).add H).sub J).congr
  filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
  simpa only [Pi.sub_apply,Pi.add_apply] using (edge3_expand (a:=a) X.1).symm

theorem edge3_exact{a:ℝ}(A:1<a):
    (∫x,edge3 a x ∂μ)=6*(1/2:ℝ)^(a-1)/((a-1)*a*(a+1)*(a+2)):=by
  have F:=rpow_half_integrable (show -1<a-2 by linarith)
  have G:=(rpow_half_integrable (show -1<a-1 by linarith)).const_mul 6
  have H:=(rpow_half_integrable (show -1<a by linarith)).const_mul 12
  have J:=(rpow_half_integrable (show -1<a+1 by linarith)).const_mul 8
  have E1:=integral_sub ((F.sub G).add H) J
  have E2:=integral_add (F.sub G) H
  have E3:=integral_sub F G
  simp only [Pi.sub_apply,Pi.add_apply] at E1 E2 E3
  have E0:(∫x,edge3 a x ∂μ)=(∫x,x^(a-2)-6*x^(a-1)+12*x^a-8*x^(a+1) ∂μ):=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) half_measurable] with x X
    exact edge3_expand X.1
  rw [E0,E1,E2,E3,integral_const_mul,integral_const_mul,integral_const_mul]
  have U0:(∫ x,x^(a-2) ∂μ)=(1/2:ℝ)^(a-1)/(a-1):=by
    simpa only [show a-1-1=a-2 by ring] using (base_power (show 0<a-1 by linarith))
  have U1:(∫ x,x^(a-1) ∂μ)=(1/2:ℝ)^a/a:=base_power (show 0<a by linarith)
  have U2:(∫ x,x^a ∂μ)=(1/2:ℝ)^(a+1)/(a+1):=by
    simpa only [show a+1-1=a by ring] using (base_power (show 0<a+1 by linarith))
  have U3:(∫ x,x^(a+1) ∂μ)=(1/2:ℝ)^(a+2)/(a+2):=by
    simpa only [show a+2-1=a+1 by ring] using (base_power (show 0<a+2 by linarith))
  rw [U0,U1,U2,U3]
  have P(j:ℕ): (1/2:ℝ)^(a-1+(j:ℝ))=(1/2:ℝ)^(a-1)*(1/2:ℝ)^j:=by
    rw [rpow_add (by norm_num:0<(1/2:ℝ)),rpow_natCast]
  have P1:(1/2:ℝ)^a=(1/2:ℝ)^(a-1)/2:=by
    have E:=P 1
    norm_num at E ⊢
    linarith only [E]
  have P2:(1/2:ℝ)^(a+1)=(1/2:ℝ)^(a-1)/4:=by
    have E:=P 2
    norm_num at E ⊢
    rw [show a-1+2=a+1 by ring] at E
    linarith only [E]
  have P3:(1/2:ℝ)^(a+2)=(1/2:ℝ)^(a-1)/8:=by
    have E:=P 3
    norm_num at E ⊢
    rw [show a-1+3=a+2 by ring] at E
    linarith only [E]
  rw [P1,P2,P3]
  field_simp [show a-1≠0 by linarith,show a≠0 by linarith,show a+1≠0 by linarith,show a+2≠0 by linarith]
  <;>ring

#print axioms edge3_int
#print axioms edge3_exact
end AdS5CFT4.Localization.DefectBootstrap

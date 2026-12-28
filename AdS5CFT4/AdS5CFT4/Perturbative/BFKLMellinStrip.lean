import AdS5CFT4.Perturbative.BFKLPlaneMeasure

/-! # Real Mellin strip of the original two-dimensional dipole kernel

A real radial power is not a bounded Fourier test. We return to the
Cartesian integral and prove absolute integrability anew: the exponential
in log-radius consumes |s| of the unit tail damping, so |s|<1 remains.
The symmetric Mellin parameter is γ=(s+1)/2. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Regge.Collinear
open Real Filter MeasureTheory Set
set_option linter.unusedSimpArgs false

def powerTest (s x:ℝ):=exp (s*x)
def weighted (s x:ℝ):=|powerTest s x-1| *transfer x
def upper (b x:ℝ):=π*(1+2*|x|)*exp (-b*|x|)
theorem exp_difference (q:ℝ):|exp q-1|≤|q| *exp |q|:=by
  rcases le_or_gt 0 q with Q|Q
  · rw [abs_of_nonneg Q,abs_of_nonneg (sub_nonneg.mpr (one_le_exp Q))]
    have E:=mul_le_mul_of_nonneg_right (add_one_le_exp (-q)) (exp_pos q).le
    rw [←exp_add,neg_add_cancel,exp_zero] at E;linarith
  · rw [abs_of_neg Q,abs_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr Q))]
    have E:=add_one_le_exp q
    have U:=mul_le_mul_of_nonneg_left (one_le_exp (neg_nonneg.mpr Q.le)) (neg_nonneg.mpr Q.le)
    linarith

theorem damped_tail {b:ℝ} (B:0<b):Integrable (upper b):=by
  have W (n:ℕ):Integrable (fun x:ℝ=>Wheel.tailMoment b n |x|):=by
    apply Integrable.of_integral_ne_zero;rw [integral_comp_abs,(Wheel.tail_value B n).2];positivity
  apply (((W 0).add ((W 1).const_mul 2)).const_mul π).congr
  filter_upwards with x;unfold upper Wheel.tailMoment;simp only [Pi.add_apply,zero_pow,one_pow,pow_zero,pow_one,one_mul];ring

theorem weight_L1 {s:ℝ} (S:|s|<1):Integrable (weighted s):=by
  have B:0<1-|s|:=by linarith
  apply ((damped_tail B).const_mul |s|).mono' (show Measurable (weighted s) by unfold weighted powerTest transfer;fun_prop).aestronglyMeasurable
  apply Eventually.of_forall;intro x
  change ‖|exp (s*x)-1| *transfer x‖≤|s| *upper (1-|s|) x
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (transfer_nonneg _))]
  calc _≤(|s*x| *exp |s*x|)*transfer x:=mul_le_mul_of_nonneg_right (exp_difference _) (transfer_nonneg _)
       _= (|s| *exp (|s| *|x|))*(|x| *transfer x):=by rw [abs_mul];ring
       _≤ (|s| *exp (|s| *|x|))*major x:=mul_le_mul_of_nonneg_left (collinear_major _) (by positivity)
       _= _:=by unfold upper major;rw [show -(1-|s|)*|x|= |s| *|x|+ -|x| by ring,exp_add];ring

theorem radial_L1 {s:ℝ} (S:|s|<1):IntegrableOn (radialBound (powerTest s)) boxR:=by
  apply (integrable_comp_exp _).mp
  apply (base_L1.add (weight_L1 S)).congr
  filter_upwards with u;simp only [radialBound,powerTest,mul_zero,exp_zero,abs_one,one_mul,smul_eq_mul,log_exp,Pi.add_apply,weighted]
  rw [←log_transfer,←log_base];ring

theorem shell_L1 {s:ℝ} (S:|s|<1):Integrable (logShell (powerTest s)):=by
  have I:Integrable (fun u=>(powerTest s u-1)*transfer u):=by
    apply (weight_L1 S).mono' (show Measurable (fun u=>(powerTest s u-1)*transfer u) by unfold powerTest transfer;fun_prop).aestronglyMeasurable
    exact Eventually.of_forall fun u=>by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (transfer_nonneg _)];exact le_rfl
  apply (base_L1.add I).congr
  filter_upwards with u;simp [logShell,powerTest]

def rem (γ x:ℝ):=4*exp (-2*x)*(cosh (2*γ*x)-1)/(1-exp (-2*x))
def colShell (γ x:ℝ):=2*exp (-(2*γ)*x)+rem γ x

private theorem fold_rat {p q:ℝ} (P:1<p) (Q:0<q):
    2*π/(1+p)+(q/p-1)*(2*π*p⁻¹/(1-p⁻¹^2))+
    (2*π/(1+p)+(p/q-1)*(2*π*p⁻¹/(1-p⁻¹^2)))=π*(2*q⁻¹+4*(p^2)⁻¹*((q+q⁻¹)/2-1)/(1-(p^2)⁻¹)):=by
  have p0:0<p:=by linarith
  have d:1-(p^2)⁻¹=(p^2-1)/p^2:=by field_simp [p0.ne']
  simp only [inv_pow];rw [d]
  field_simp [p0.ne',Q.ne',show 1+p≠0 by positivity,show p^2-1≠0 by nlinarith] <;>ring

theorem fold (γ:ℝ) {x:ℝ} (X:0<x):
    logShell (powerTest (2*γ-1)) x+logShell (powerTest (2*γ-1)) (-x)=π*colShell γ x:=by
  let p:=exp x;let q:=exp (2*γ*x)
  have P:1<p:=one_lt_exp_iff.mpr X
  have Q:0<q:=exp_pos _
  have J:exp ((2*γ-1)*x)=q/p:=by rw [show (2*γ-1)*x=2*γ*x-x by ring,exp_sub]
  have H:exp ((2*γ-1)* -x)=p/q:=by rw [show (2*γ-1)* -x=x-2*γ*x by ring,exp_sub]
  have K:exp (-2*x)=(p^2)⁻¹:=by rw [show -2*x= -(x+x) by ring,exp_neg,exp_add,pow_two]
  have C:cosh (2*γ*x)=(q+q⁻¹)/2:=by rw [cosh_eq,exp_neg]
  simp only [logShell,powerTest,mul_zero,exp_zero,one_mul,base,transfer,abs_neg,abs_of_pos X,colShell,rem,J,H,K,C]
  rw [show -(2*γ)*x= -(2*γ*x) by ring];simp only [exp_neg]
  exact fold_rat P Q

theorem plane_strip {γ:ℝ} (G:0<γ) (H:γ<1):
    Integrable (dipole (powerTest (2*γ-1))) ∧ (∫z:ℂ,dipole (powerTest (2*γ-1)) z)/(2*π)=∫x in Ioi (0:ℝ),colShell γ x:=by
  let f:=logShell (powerTest (2*γ-1))
  have S:|2*γ-1|<1:=abs_lt.mpr ⟨by linarith,by linarith⟩
  have I:Integrable f:=shell_L1 S
  obtain ⟨A,B⟩:=plane_of_bound (F:=powerTest (2*γ-1)) (by unfold powerTest;fun_prop) (radial_L1 S)
  refine ⟨A,B.trans ?_⟩
  have N:(∫x in Iic (0:ℝ),f x)=(∫x in Ioi 0,f (-x)):=by simpa using (integral_comp_neg_Ioi 0 f).symm
  have V:IntegrableOn (fun x=>f (-x)) (Ioi 0):=I.comp_neg.integrableOn
  change (∫x:ℝ,f x)/π=_
  rw [←intervalIntegral.integral_Iic_add_Ioi (b:=0) I.integrableOn I.integrableOn,N,add_comm,←integral_add I.integrableOn V]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx=>fold γ hx),integral_const_mul]
  field_simp [pi_ne_zero]

end AdS5CFT4.Perturbative.Regge.Collinear
#print axioms AdS5CFT4.Perturbative.Regge.Collinear.plane_strip

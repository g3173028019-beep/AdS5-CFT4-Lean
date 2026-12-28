import AdS5CFT4.Moduli.D3SchwingerQuartic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Exact proper-time infrared threshold from the previously
independent magnetic heat kernel and one complex W supertrace.
Real one-loop integrability is controlled by the same B=M²
threshold that occurs in the actual classical W lowest Landau
mode. At the threshold the *density* is still IR-integrable in
four dimensions (the two remaining momenta give the s⁻² tail).
-/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real Filter MeasureTheory Set
open scoped Topology

def magneticIntegrand(M B s:ℝ):ℝ:=exp (-(M^2)*s)*orbitalTrace B s*spinTrace (B*s)/s

def tailFactor(B s:ℝ):ℝ:=(1-exp (-B*s))^3/(1+exp (-B*s))

theorem actual_magnetic_tail{B s:ℝ}(bp:0<B)(sp:0<s)(M:ℝ):
    magneticIntegrand M B s=B/(8*π^2)*exp ((B-M^2)*s)/s^2*tailFactor B s:=by
  have E:0<B*s:=mul_pos bp sp
  have sh:0<sinh (B*s):=sinh_pos_iff.mpr E
  have U:0<exp (-B*s):=exp_pos _
  have v:exp (-(B*s))=exp (-B*s):=by congr 1;ring
  have prod:exp (B*s)*exp (-B*s)=1:=by rw [←exp_add,show B*s+ -B*s=0 by ring,exp_zero]
  have nu:exp (-B*s)≠1:=by intro H;have P:=exp_lt_exp.mpr (show -B*s<0 by nlinarith);rw [H,exp_zero] at P;linarith
  have ex:exp (B*s)=1/exp (-B*s):=(eq_div_iff U.ne').mpr prod
  have c:cosh (B*s)-1=(1-exp (-B*s))^2/(2*exp (-B*s)):=by
    rw [cosh_eq,v,ex];field_simp [U.ne'];ring
  have h:sinh (B*s)=(1-exp (-B*s)^2)/(2*exp (-B*s)):=by
    rw [sinh_eq,v,ex];field_simp [U.ne'] <;>ring
  have H:exp ((B-M^2)*s)=exp (-(M^2)*s)/exp (-B*s):=by rw [←exp_sub];congr 1;ring
  have upper:exp (-B*s)<1:=by rw [←exp_zero];apply exp_lt_exp.mpr;nlinarith
  have ne1:1-exp (-B*s)≠0:=sub_ne_zero.mpr nu.symm
  have ne2:1+exp (-B*s)≠0:=by positivity
  have nesq:1-exp (-B*s)^2≠0:=by rw [show 1-exp (-B*s)^2=(1-exp (-B*s))*(1+exp (-B*s)) by ring];exact mul_ne_zero ne1 ne2
  unfold magneticIntegrand tailFactor
  rw [four_dimensional_heat bp sp,finite_supertrace,c,h,H]
  generalize hu:exp (-B*s)=u at U ne1 ne2 nesq ⊢
  rw [show 1-u^2=(1-u)*(1+u) by ring]
  field_simp [sp.ne',bp.ne',pi_pos.ne',U.ne',ne1,ne2] <;>ring

theorem tailFactor_bounds{B s:ℝ}(bp:0<B)(sp:0<s):0≤tailFactor B s ∧ tailFactor B s≤1:=by
  have lower:0≤exp (-B*s):=(exp_pos _).le
  have upper:exp (-B*s)≤1:=by rw [←exp_zero];apply exp_le_exp.mpr;nlinarith
  unfold tailFactor
  constructor
  · exact div_nonneg (pow_nonneg (sub_nonneg.mpr upper) _) (by positivity)
  · apply (div_le_one (by positivity:0<1+exp (-B*s))).mpr
    have K: (1-exp (-B*s))^3≤1^3:=pow_le_pow_left₀ (sub_nonneg.mpr upper) (by linarith) _
    nlinarith

theorem tailFactor_limit{B:ℝ}(bp:0<B):Tendsto (tailFactor B) atTop (𝓝 1):=by
  have l:Tendsto (fun s:ℝ=>exp (-B*s)) atTop (𝓝 0):=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr bp))
  have C:Tendsto (fun _:ℝ=>(1:ℝ)) atTop (𝓝 1):=tendsto_const_nhds
  have N:=(C.sub l).pow 3
  have D: Tendsto (fun s:ℝ=>1+exp (-B*s)) atTop (𝓝 (1+0)):=tendsto_const_nhds.add l
  have J:=N.div D (by norm_num)
  change Tendsto (tailFactor B) atTop (𝓝 ((1-0)^3/(1+0))) at J
  simpa using J

theorem threshold_asymptotic{B:ℝ}(bp:0<B)(M:ℝ):
    Tendsto (fun s:ℝ=>s^2*exp ((M^2-B)*s)*magneticIntegrand M B s) atTop (𝓝 (B/(8*π^2))):=by
  have J: Tendsto (fun s:ℝ=>B/(8*π^2)*tailFactor B s) atTop (𝓝 (B/(8*π^2)*1)):=(tailFactor_limit bp).const_mul _
  rw [mul_one] at J
  refine J.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s sp
  rw [actual_magnetic_tail bp sp M]
  symm
  have ee:exp ((M^2-B)*s)*exp ((B-M^2)*s)=1:=by rw [←exp_add,show (M^2-B)*s+(B-M^2)*s=0 by ring,exp_zero]
  calc _= (B/(8*π^2))*tailFactor B s*(exp ((M^2-B)*s)*exp ((B-M^2)*s)):=by field_simp [sp.ne'] <;>ring
    _=_:=by rw [ee,mul_one]

theorem ultraviolet_extension{B s:ℝ}(bp:0<B)(sp:0<s)(M:ℝ):
    magneticIntegrand M B s=B^4/(16*π^2)*proper (M^2) B s:=by
  unfold magneticIntegrand proper
  rw [four_dimensional_heat bp sp,abs_of_pos bp]
  calc _=exp (-(M^2)*s)/(16*π^2*s^3)*((B*s)/sinh (B*s)*spinTrace (B*s)):=by ring
    _=_:=by rw [orbit_spin_factor];field_simp [sp.ne'] <;>ring

theorem actual_IR_integrable{B:ℝ}(bp:0<B)(M:ℝ)(hm:B≤M^2):
    IntegrableOn (magneticIntegrand M B) (Ioi 1):=by
  have D:IntegrableOn (fun s:ℝ=>B/(8*π^2)*s^(-2:ℝ)) (Ioi 1):=
    (integrableOn_Ioi_rpow_of_lt (by norm_num: (-2:ℝ) < -1) zero_lt_one).const_mul _
  have T:Continuous (tailFactor B):=by unfold tailFactor;fun_prop (disch:=intro x;positivity)
  have E:Continuous (fun s:ℝ=>B/(8*π^2)*exp ((B-M^2)*s)):=by fun_prop
  have C:ContinuousOn (fun s:ℝ=>B/(8*π^2)*exp ((B-M^2)*s)/s^2*tailFactor B s) (Ioi 1):=
    (E.continuousOn.div (continuous_id.pow 2).continuousOn (fun s hs=>pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hs)))).mul T.continuousOn
  have C':ContinuousOn (magneticIntegrand M B) (Ioi 1):=C.congr (fun s hs=>actual_magnetic_tail bp (zero_lt_one.trans hs) M)
  apply D.mono' (C'.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have sp:0<s:=zero_lt_one.trans hs
  rw [actual_magnetic_tail bp sp,Real.norm_eq_abs,abs_of_nonneg (by
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) (exp_pos _).le) (sq_nonneg _)) (tailFactor_bounds bp sp).1)]
  rw [rpow_neg sp.le,rpow_two]
  have E:exp ((B-M^2)*s)≤1:=by rw [←exp_zero];apply exp_le_exp.mpr;exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) sp.le
  calc _≤B/(8*π^2)*exp ((B-M^2)*s)/s^2*1:=mul_le_mul_of_nonneg_left (tailFactor_bounds bp sp).2 (by positivity)
    _≤_:=by rw [mul_one,div_eq_mul_inv];gcongr;exact mul_le_of_le_one_right (by positivity) E

theorem actual_UV_integrable{B:ℝ}(bp:0<B)(M:ℝ):IntegrableOn (magneticIntegrand M B) (Ioc 0 1):=by
  have F:Continuous (fun s:ℝ=>form (|B| * s)):=form_cont.comp (continuous_const.mul continuous_id)
  have C:Continuous (fun s=>B^4/(16*π^2)*proper (M^2) B s):=by unfold proper;exact continuous_const.mul (((continuous_id.mul (by fun_prop)).mul F))
  have J:IntegrableOn (fun s=>B^4/(16*π^2)*proper (M^2) B s) (Icc 0 1):=C.continuousOn.integrableOn_Icc
  exact (J.mono_set Ioc_subset_Icc_self).congr_fun (fun s hs=>(ultraviolet_extension bp hs.1 M).symm) measurableSet_Ioc

theorem actual_proper_time_converges{B:ℝ}(bp:0<B)(M:ℝ)(hm:B≤M^2):IntegrableOn (magneticIntegrand M B) (Ioi 0):=by
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num)]
  exact (actual_UV_integrable bp M).union (actual_IR_integrable bp M hm)

theorem supercritical_tail_grows{B:ℝ}(bp:0<B)(M:ℝ)(hm:M^2<B):
    Tendsto (magneticIntegrand M B) atTop atTop:=by
  have P:Tendsto (fun s:ℝ=>exp ((B-M^2)*s)/s^2) atTop atTop:=by
    simpa [Real.rpow_two,mul_comm] using tendsto_exp_mul_div_rpow_atTop (2:ℝ) (B-M^2) (sub_pos.mpr hm)
  have K:=((tailFactor_limit bp).const_mul (B/(8*π^2)))
  have h:0<B/(8*π^2)*1:=by positivity
  have V:=Filter.Tendsto.pos_mul_atTop h K P
  refine V.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s sp
  rw [actual_magnetic_tail bp sp];ring

theorem actual_proper_time_diverges{B:ℝ}(bp:0<B)(M:ℝ)(hm:M^2<B):¬IntegrableOn (magneticIntegrand M B) (Ioi 0):=by
  intro H
  obtain ⟨a,ha⟩:=eventually_atTop.1 ((tendsto_atTop.1 (supercritical_tail_grows bp M hm)) 1)
  let b:=max a 1
  have sub:Ioi b ⊆ Ioi 0:=by
    intro x hx;exact zero_lt_one.trans_le ((le_max_right a 1).trans (show b<x from hx).le)
  have D:IntegrableOn (fun _s:ℝ=>(1:ℝ)) (Ioi b):=by
    apply (H.mono_set sub).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have h:=ha s ((le_max_left a 1).trans hs.le)
    simpa [Real.norm_eq_abs,abs_of_nonneg (show 0≤magneticIntegrand M B s by linarith)] using h
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (a:=b) (s:=0) (by norm_num) (by simpa using D)

theorem exact_magnetic_integrability{B:ℝ}(bp:0<B)(M:ℝ):
    IntegrableOn (magneticIntegrand M B) (Ioi 0)↔B≤M^2:=by
  constructor
  · intro H;by_contra! h;exact actual_proper_time_diverges bp M h H
  · exact actual_proper_time_converges bp M
#print axioms actual_magnetic_tail
#print axioms threshold_asymptotic
#print axioms exact_magnetic_integrability
end AdS5CFT4.Moduli.Schwinger

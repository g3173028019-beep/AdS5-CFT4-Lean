import AdS5CFT4.Protected.GlobalQuarticContactLogKernel
import AdS5CFT4.Protected.ContactParameters
import Mathlib.MeasureTheory.Integral.Prod
/-! Uniform logarithmic coefficient after the remaining true
angular Feynman parameter integration. The endpoint logarithms
at t=0,1 are integrable in the actual interval measure; no exchange
of an unbounded pointwise limit under the integral is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.ContactLog
open Real MeasureTheory Set Filter
open scoped Interval Topology
set_option maxHeartbeats 400000
local notation "muI" => (volume.restrict (Ioo (0:ℝ) 1))

def angularWeight(n:ℕ)(t:ℝ):ℝ:=t^n*(1-t)^n
def angularParam(U t:ℝ):ℝ:=U*t*(1-t)
def angularIntegral(n:ℕ)(U:ℝ):ℝ:=∫t,angularWeight n t*elem n (angularParam U t) ∂muI
def angularMass(n:ℕ):ℝ:=∫t,angularWeight n t ∂muI

def errorBound(n:ℕ)(t:ℝ):ℝ:=2*(n:ℝ)+1+|log t|+|log (1-t)|
def errorMass(n:ℕ):ℝ:=∫t,errorBound n t ∂muI

lemma absdiff (a b:ℝ):|a-b|≤|a|+|b|:=by simpa [sub_eq_add_neg] using abs_add_le a (-b)

lemma elem_measurable(n:ℕ):Measurable (elem n):=by
 have H:Measurable (Function.uncurry (kernel n)):=by unfold Function.uncurry kernel q den;fun_prop
 have E:(fun a=>∫t,kernel n a t ∂muI)=elem n:=by
   funext a;unfold elem
   rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
 rw [←E]
 exact H.stronglyMeasurable.integral_prod_right.measurable

lemma weight_bounds(n:ℕ){t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0≤angularWeight n t∧angularWeight n t≤1:=by
 have Q:0≤1-t:=by linarith [ht.2]
 have R:1-t≤1:=by linarith [ht.1]
 unfold angularWeight
 exact ⟨by positivity [ht.1],mul_le_one₀ (pow_le_one₀ ht.1.le ht.2.le) (pow_nonneg Q _) (pow_le_one₀ Q R)⟩
lemma param_bounds {U t:ℝ}(hU:U∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
 0<angularParam U t∧angularParam U t<1:=by
 have Q:0<1-t:=by linarith [ht.2]
 have R:1-t≤1:=by linarith [ht.1]
 have P:0<U*t:=mul_pos hU.1 ht.1
 unfold angularParam
 exact ⟨mul_pos P Q,lt_of_le_of_lt (mul_le_of_le_one_right P.le R) (lt_of_le_of_lt (mul_le_of_le_one_right hU.1.le ht.2.le) hU.2)⟩

theorem literal_angular_error(n:ℕ){U t:ℝ}(hU:U∈Ioo (0:ℝ) 1)(ht:t∈Ioo (0:ℝ) 1):
 |angularWeight n t*elem n (angularParam U t)+log U*angularWeight n t|≤errorBound n t:=by
 obtain ⟨h0,h1⟩:=param_bounds hU ht
 have E:=uniform_log_error n h0 h1
 have Q:0<1-t:=sub_pos.mpr ht.2
 have A:log (angularParam U t)=log U+log t+log (1-t):=by
   unfold angularParam
   rw [log_mul (mul_ne_zero hU.1.ne' ht.1.ne') Q.ne',log_mul hU.1.ne' ht.1.ne']
 obtain ⟨w0,w1⟩:=weight_bounds n ht
 rw [show angularWeight n t*elem n (angularParam U t)+log U*angularWeight n t=
   angularWeight n t*(elem n (angularParam U t)+log (angularParam U t)-log t-log (1-t)) by rw [A];ring,abs_mul,abs_of_nonneg w0]
 let e:=elem n (angularParam U t)+log (angularParam U t)
 have E':|e|≤2*(n:ℝ)+1:=E
 have B:|e-log t-log (1-t)|≤errorBound n t:=by
   have F:=absdiff (e-log t) (log (1-t))
   have G:=absdiff e (log t)
   unfold errorBound
   linarith only [F,G,E']
 exact (mul_le_of_le_one_left (abs_nonneg _) w1).trans B

lemma weight_integrable(n:ℕ):Integrable (angularWeight n) muI:=by
 have H:IntervalIntegrable (angularWeight n) volume 0 1:=by
   apply Continuous.intervalIntegrable;unfold angularWeight;fun_prop
 have I:Integrable (angularWeight n) (volume.restrict (Ioc (0:ℝ) 1)):=H.1
 exact I.mono_measure (Measure.restrict_mono (Ioo_subset_Ioc_self : Ioo (0:ℝ) 1 ⊆ Ioc 0 1) le_rfl)
lemma error_integrable(n:ℕ):Integrable (errorBound n) muI:=by
 have L:IntervalIntegrable log volume (0:ℝ) 1:=intervalIntegral.intervalIntegrable_log'
 have R:IntervalIntegrable (fun t:ℝ=>log (1-t)) volume 0 1:=by
   simpa using (L.symm.comp_sub_left 1)
 have H:IntervalIntegrable (errorBound n) volume 0 1:=
   ((intervalIntegrable_const.add L.abs).add R.abs)
 have I:Integrable (errorBound n) (volume.restrict (Ioc (0:ℝ) 1)):=H.1
 exact I.mono_measure (Measure.restrict_mono (Ioo_subset_Ioc_self : Ioo (0:ℝ) 1 ⊆ Ioc 0 1) le_rfl)

lemma angular_error_integrable(n:ℕ){U:ℝ}(hU:U∈Ioo (0:ℝ) 1):
 Integrable (fun t=>angularWeight n t*elem n (angularParam U t)+log U*angularWeight n t) muI:=by
 have E:Measurable (fun t=>angularWeight n t*elem n (angularParam U t)+log U*angularWeight n t):=by
   have H:Measurable (angularWeight n):=by unfold angularWeight;fun_prop
   have J:Measurable (angularParam U):=by unfold angularParam;fun_prop
   exact ((H.mul ((elem_measurable n).comp J)).add (measurable_const.mul H))
 apply (error_integrable n).mono' E.aestronglyMeasurable
 filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
 simpa [Real.norm_eq_abs] using literal_angular_error n hU ht

theorem angular_integrable(n:ℕ){U:ℝ}(hU:U∈Ioo (0:ℝ) 1):
 Integrable (fun t=>angularWeight n t*elem n (angularParam U t)) muI:=by
 convert (angular_error_integrable n hU).sub ((weight_integrable n).const_mul (log U)) using 1
 funext t;simp

theorem actual_angular_mass(n:ℕ):angularMass n=AdS5CFT4.Protected.Witten.Contact.beta ((n:ℝ)+1) ((n:ℝ)+1):=by
 unfold angularMass angularWeight AdS5CFT4.Protected.Witten.Contact.beta
 rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
 have H:=AdS5CFT4.Protected.Witten.Contact.beta_integral (u:=(n:ℝ)+1) (v:=(n:ℝ)+1) (by positivity) (by positivity)
 simpa [Real.rpow_natCast] using H

theorem true_angular_log_bound(n:ℕ){U:ℝ}(hU:U∈Ioo (0:ℝ) 1):
 |angularIntegral n U+log U*angularMass n|≤errorMass n:=by
 unfold angularIntegral angularMass errorMass
 rw [←integral_const_mul,←integral_add (angular_integrable n hU) ((weight_integrable n).const_mul (log U))]
 calc _≤∫t,|angularWeight n t*elem n (angularParam U t)+log U*angularWeight n t| ∂muI:=by
       simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=muI) (fun t=>angularWeight n t*elem n (angularParam U t)+log U*angularWeight n t)
      _≤_:=by
       apply integral_mono_ae (angular_error_integrable n hU).abs (error_integrable n)
       filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
       exact literal_angular_error n hU ht

theorem physical_angular_log_limit(n:ℕ):
 Tendsto (fun U=>angularIntegral n U/(-log U)) (𝓝[>] 0) (𝓝 (angularMass n)):=by
 have P:Tendsto (fun U:ℝ=> -log U) (𝓝[>] 0) atTop:=tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
 have H:Tendsto (fun U:ℝ=>errorMass n/(-log U)) (𝓝[>] 0) (𝓝 0):=by
   simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp P).const_mul (errorMass n)
 have E:Tendsto (fun U:ℝ=>angularIntegral n U/(-log U)-angularMass n) (𝓝[>] 0) (𝓝 0):=by
   apply squeeze_zero_norm' _ H
   filter_upwards [self_mem_nhdsWithin, (show Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num)))] with U hU h1
   have Q:0< -log U:=neg_pos.mpr (log_neg hU h1)
   have B:=true_angular_log_bound n ⟨hU,h1⟩
   rw [Real.norm_eq_abs,show angularIntegral n U/(-log U)-angularMass n=
      (angularIntegral n U+log U*angularMass n)/(-log U) by
        apply (eq_div_iff Q.ne').2
        rw [sub_mul,div_mul_cancel₀ _ Q.ne']
        ring,
      abs_div,abs_of_pos Q]
   exact div_le_div_of_nonneg_right B Q.le
 have T:=E.add (tendsto_const_nhds (x:=angularMass n) : Tendsto (fun _ :ℝ=>angularMass n) (𝓝[>] 0) (𝓝 (angularMass n)))
 convert T using 1 <;>first | simp | (funext U;ring)

#print axioms actual_angular_mass
#print axioms true_angular_log_bound
#print axioms physical_angular_log_limit
end AdS5CFT4.Protected.GlobalQuartic.ContactLog

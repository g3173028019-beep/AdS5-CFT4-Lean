import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! Uniform real logarithmic endpoint estimate for the elementary
zero-balanced contact parameter integral. For p=n+1, set t=s/(1+s)
in ∫₀∞ s^(p−1)/[(1+s)^p(1+a s)^p] ds. On the unit interval the
integrand is [t(1−t)/(1−t+a t)]^n/(1−t+a t). Its actual difference
from the exactly integrable inverse denominator has bounded total
mass 2n. This supplies the true log coefficient without assuming a
complex Mellin contour or a formal asymptotic expansion. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalQuartic.ContactLog
open Real Set MeasureTheory
open scoped Interval

def den(a t:ℝ):ℝ:=1-t+a*t
def q(a t:ℝ):ℝ:=t*(1-t)/den a t
def kernel(n:ℕ)(a t:ℝ):ℝ:=q a t^n/den a t
def elem(n:ℕ)(a:ℝ):ℝ:=∫t in (0:ℝ)..1,kernel n a t

lemma den_pos {a t:ℝ}(ha:0<a)(ht:t∈Icc (0:ℝ) 1):0<den a t:=by
 unfold den
 rcases eq_or_lt_of_le ht.2 with e|h
 · rw [e];simpa using ha
 · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ha.le ht.1)

lemma q_bounds {a t:ℝ}(ha:0<a)(ht:t∈Icc (0:ℝ) 1):0≤q a t∧q a t≤1:=by
 have Q:=den_pos ha ht
 have D:0≤1-t:=by linarith [ht.2]
 constructor
 · unfold q;positivity [ht.1]
 · unfold q
   apply (div_le_one Q).2
   unfold den
   linarith [mul_le_mul_of_nonneg_right ht.2 D,mul_nonneg ha.le ht.1]

lemma one_sub_pow_bound {t:ℝ}(h0:0≤t)(h1:t≤1)(n:ℕ):1-t^n≤(n:ℝ)*(1-t):=by
 induction n with
 | zero=>simp
 | succ n ih=>
   have E:t^n≤1:=pow_le_one₀ h0 h1
   have F:0≤1-t:=sub_nonneg.mpr h1
   have H:=mul_le_mul_of_nonneg_right E F
   push_cast
   rw [pow_succ]
   nlinarith

lemma pointwise_sandwich(n:ℕ){a t:ℝ}(ha:0<a)(ht:t∈Icc (0:ℝ) 1):
 0≤(den a t)⁻¹-kernel n a t ∧
 (den a t)⁻¹-kernel n a t≤(n:ℝ)*(1+a/(den a t)^2):=by
 have D:=den_pos ha ht
 obtain ⟨h0,h1⟩:=q_bounds ha ht
 have E:(den a t)⁻¹-kernel n a t=(1-q a t^n)/den a t:=by unfold kernel;ring
 rw [E]
 constructor
 · exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ h0 h1)) D.le
 · have B:=div_le_div_of_nonneg_right (one_sub_pow_bound h0 h1 n) D.le
   have C:(1-q a t)/den a t=((1-t)^2+a*t)/(den a t)^2:=by unfold q;field_simp [D.ne'];unfold den;ring
   have H:0≤1-t:=by linarith [ht.2]
   have J:1-t≤den a t:=by unfold den;linarith [mul_nonneg ha.le ht.1]
   have K:(1-t)^2≤(den a t)^2:=by nlinarith
   have M:a*t≤a:=by nlinarith [ht.2]
   have Z:((1-t)^2+a*t)/(den a t)^2≤1+a/(den a t)^2:=by
     calc _≤((den a t)^2+a)/(den a t)^2:=div_le_div_of_nonneg_right (add_le_add K M) (sq_nonneg _)
       _=_:=by rw [add_div,div_self (pow_ne_zero 2 D.ne')]
   calc _≤(n:ℝ)*(1-q a t)/den a t:=B
      _=(n:ℝ)*((1-q a t)/den a t):=by ring
      _≤_:=by rw [C];exact mul_le_mul_of_nonneg_left Z (by positivity)

lemma continuous_den(a:ℝ):Continuous (den a):=by unfold den;fun_prop
lemma den_nonzero {a:ℝ}(ha:0<a):∀t∈Icc (0:ℝ) 1,den a t≠0:=fun _ ht=>(den_pos ha ht).ne'
lemma inv_cont {a:ℝ}(ha:0<a):ContinuousOn (fun t=>(den a t)⁻¹) (Icc (0:ℝ) 1):=
 (continuous_den a).continuousOn.inv₀ (den_nonzero ha)
lemma quad_cont {a:ℝ}(ha:0<a):ContinuousOn (fun t=>a/(den a t)^2) (Icc (0:ℝ) 1):=
 continuousOn_const.div ((continuous_den a).continuousOn.pow 2) (fun t ht=>pow_ne_zero 2 (den_nonzero ha t ht))
lemma kernel_cont(n:ℕ){a:ℝ}(ha:0<a):ContinuousOn (kernel n a) (Icc (0:ℝ) 1):=by
 have Q:ContinuousOn (q a) (Icc (0:ℝ) 1):=by
   unfold q
   exact (show ContinuousOn (fun t:ℝ=>t*(1-t)) _ by fun_prop).div
     (continuous_den a).continuousOn (den_nonzero ha)
 unfold kernel
 exact (Q.pow n).div (continuous_den a).continuousOn (den_nonzero ha)

lemma exact_inv_mass {a:ℝ}(ha:0<a)(h1:a<1):
 (∫t in (0:ℝ)..1,(den a t)⁻¹)= -log a/(1-a):=by
 have E:∀t∈uIcc (0:ℝ) 1,HasDerivAt (fun x=> -log (den a x)/(1-a)) ((den a t)⁻¹) t:=by
   intro t ht
   rw [uIcc_of_le zero_le_one] at ht
   have D:HasDerivAt (den a) (a-1) t:=by
     unfold den
     convert ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_id t).const_mul a) using 1
     · funext x; simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;>ring
     · ring
   apply ((D.log (den_pos ha ht).ne').neg.div_const (1-a)).congr_deriv
   field_simp [(den_pos ha ht).ne',(sub_pos.mpr h1).ne'];ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt E]
 · simp [den]
 · exact (inv_cont ha).intervalIntegrable_of_Icc zero_le_one

lemma exact_quad_mass {a:ℝ}(ha:0<a):
 (∫t in (0:ℝ)..1,a/(den a t)^2)=1:=by
 have E:∀t∈uIcc (0:ℝ) 1,HasDerivAt (fun x=>a*x/den a x) (a/(den a t)^2) t:=by
   intro t ht
   rw [uIcc_of_le zero_le_one] at ht
   have D:HasDerivAt (den a) (a-1) t:=by
     unfold den
     convert ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).add ((hasDerivAt_id t).const_mul a) using 1
     · funext x; simp only [Pi.add_apply,Pi.sub_apply,id_eq] <;>ring
     · ring
   apply (((hasDerivAt_id t).const_mul a).div D (den_pos ha ht).ne').congr_deriv
   simp only [id_eq]
   unfold den
   ring
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt E]
 · simp [den,ha.ne']
 · exact (quad_cont ha).intervalIntegrable_of_Icc zero_le_one

/-- Actual uniform error from the log, over the entire positive
parameter range 0<a<1. The coefficient of −log a is exactly one. -/
theorem uniform_log_error(n:ℕ){a:ℝ}(ha:0<a)(h1:a<1):
 |elem n a+log a|≤2*(n:ℝ)+1:=by
 have I:IntervalIntegrable (fun t=>(den a t)⁻¹) volume 0 1:=(inv_cont ha).intervalIntegrable_of_Icc zero_le_one
 have K:IntervalIntegrable (kernel n a) volume 0 1:=(kernel_cont n ha).intervalIntegrable_of_Icc zero_le_one
 have Q:IntervalIntegrable (fun t=>a/(den a t)^2) volume 0 1:=(quad_cont ha).intervalIntegrable_of_Icc zero_le_one
 have H:0≤(∫t in (0:ℝ)..1,(den a t)⁻¹)-elem n a:=by
   unfold elem
   rw [←intervalIntegral.integral_sub I K]
   exact intervalIntegral.integral_nonneg zero_le_one (fun t ht=>(pointwise_sandwich n ha ht).1)
 have B:(∫t in (0:ℝ)..1,(den a t)⁻¹)-elem n a≤2*(n:ℝ):=by
   unfold elem
   rw [←intervalIntegral.integral_sub I K]
   have Z:=intervalIntegral.integral_mono_on zero_le_one (I.sub K)
     ((intervalIntegrable_const.add Q).const_mul (n:ℝ)) (fun t ht=>(pointwise_sandwich n ha ht).2)
   rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const Q,
     exact_quad_mass ha,intervalIntegral.integral_const] at Z
   simp [smul_eq_mul] at Z
   linarith only [Z]
 rw [exact_inv_mass ha h1] at H B
 have M:0≤ -log a/(1-a)+log a:=by
   have P:log a≤0:=Real.log_nonpos ha.le h1.le
   field_simp [(sub_pos.mpr h1).ne'];nlinarith
 have N:-log a/(1-a)+log a≤1:=by
   have W:=Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
   rw [log_inv] at W
   have W2:=mul_le_mul_of_nonneg_left W ha.le
   rw [mul_sub,mul_inv_cancel₀ ha.ne',mul_one] at W2
   rw [show -log a/(1-a)+log a=a*(-log a)/(1-a) by field_simp [(sub_pos.mpr h1).ne'];ring]
   exact (div_le_one (sub_pos.mpr h1)).2 W2
 rw [abs_le]
 constructor <;>linarith

#print axioms pointwise_sandwich
#print axioms exact_inv_mass
#print axioms uniform_log_error
end AdS5CFT4.Protected.GlobalQuartic.ContactLog

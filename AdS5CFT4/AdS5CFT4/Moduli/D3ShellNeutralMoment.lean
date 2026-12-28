import AdS5CFT4.Protected.ContactParameters
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The actual compact two-particle low-threshold moment after the
six-dimensional angular mass coordinate is rescaled by half the
invariant energy. It is integrated in Lebesgue measure. -/
noncomputable section
namespace AdS5CFT4.Moduli.ShellNeutral
open MeasureTheory Real Set Filter
open scoped Interval Topology

def betaWeight(t:ℝ):ℝ:=t^4*sqrt (1-t^2)

theorem actual_beta_moment:(∫t in (0:ℝ)..1,betaWeight t)=π/32:=by
 let f:ℝ→ℝ:=fun u=>u^((5/2:ℝ)-1)*(1-u)^((3/2:ℝ)-1)
 have E:=intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f:=fun t:ℝ=>t^2) (f':=fun t=>2*t) (g:=f) (a:=0) (b:=1)
    (by fun_prop) (fun t _=>by simpa using (hasDerivAt_id' t).fun_pow 2)
    (fun t ht=>by have h:0<t:=ht.1;positivity)
 simp only [zero_pow (by decide:2≠0),one_pow] at E
 have H:(∫t in (0:ℝ)..1,(f ∘ fun t:ℝ=>t^2) t*(2*t))=
    2*∫t in (0:ℝ)..1,betaWeight t:=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  have R:t∈ Icc (0:ℝ) 1:=by rwa [uIcc_of_le zero_le_one] at ht
  have n:0≤1-t^2:=by nlinarith [R.1,R.2]
  have S:(t^2)^((5/2:ℝ)-1)=t^3:=by
   rw [←Real.rpow_natCast_mul R.1]
   norm_num
  have T:(1-t^2)^((3/2:ℝ)-1)=sqrt (1-t^2):=by rw [sqrt_eq_rpow];norm_num
  simp only [Function.comp_apply,f,S,T,betaWeight]
  ring
 rw [H] at E
 have B:=AdS5CFT4.Protected.Witten.Contact.beta_integral
  (u:=5/2) (v:=3/2) (by norm_num) (by norm_num)
 change (∫u in (0:ℝ)..1,f u)=Gamma (5/2)*Gamma (3/2)/Gamma (5/2+3/2) at B
 rw [B] at E
 have G3:Gamma (3/2)=sqrt π/2:=by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq];ring
 have G5:Gamma (5/2)=3*sqrt π/4:=by
  rw [show (5/2:ℝ)=3/2+1 by norm_num,Gamma_add_one (by norm_num),G3];ring
 rw [G3,G5,show (5/2+3/2:ℝ)=4 by norm_num,show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,
  Gamma_nat_eq_factorial] at E
 norm_num at E
 nlinarith [Real.sq_sqrt Real.pi_pos.le]

def shellMomentKernel(v a t:ℝ):ℝ:=betaWeight t*(sqrt (1-(a*t/(2*v))^2))^3

theorem moment_limit{v:ℝ}(vp:0<v):
 Tendsto (fun a=>∫t in (0:ℝ)..1,shellMomentKernel v a t) (𝓝[>]0) (𝓝 (π/32)):=by
 have J:=tendsto_integral_filter_of_dominated_convergence
  (μ:=volume.restrict (Ioc (0:ℝ) 1)) (l:=𝓝[>] (0:ℝ))
  (F:=fun a t=>shellMomentKernel v a t) (f:=betaWeight) (fun _=>1)
  (.of_forall fun a=>(by unfold shellMomentKernel betaWeight;fun_prop :
    Continuous (shellMomentKernel v a)).aestronglyMeasurable)
  ?_ (integrable_const _) ?_
 · simp_rw [←intervalIntegral.integral_of_le zero_le_one] at J
   rwa [actual_beta_moment] at J
 · filter_upwards [Ioo_mem_nhdsGT vp] with a ha
   filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
   have B:0≤betaWeight t:=by unfold betaWeight;positivity
   have T:t^4≤1:=pow_le_one₀ ht.1.le ht.2
   have S:sqrt (1-t^2)≤1:=by rw [sqrt_le_one];nlinarith
   have U:sqrt (1-(a*t/(2*v))^2)≤1:=by rw [sqrt_le_one];nlinarith
   rw [Real.norm_eq_abs,abs_of_nonneg (by unfold shellMomentKernel betaWeight;positivity)]
   unfold shellMomentKernel betaWeight
   have TS:t^4*sqrt (1-t^2)≤1:=by
    simpa using mul_le_mul T S (sqrt_nonneg _) (by norm_num : (0:ℝ)≤1)
   simpa using mul_le_mul TS (pow_le_one₀ (sqrt_nonneg _) U (n:=3))
    (by positivity : 0≤(sqrt (1-(a*t/(2*v))^2))^3) (by norm_num : (0:ℝ)≤1)
 · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
   have C:Continuous (fun a=>shellMomentKernel v a t):=by unfold shellMomentKernel betaWeight;fun_prop
   simpa [shellMomentKernel] using C.continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) (x:=0)
#print axioms actual_beta_moment
#print axioms moment_limit
end AdS5CFT4.Moduli.ShellNeutral

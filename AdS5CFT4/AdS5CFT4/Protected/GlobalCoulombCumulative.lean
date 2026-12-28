import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! The actual global AdS5 normalized scalar ground radial charge
distribution in x=sin²ρ. In this module Δ=n+2 (n≥0). The integrated
Gauss charge is the original regular primitive with F(0)=0,F(1)=1. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalCoulomb
open Real MeasureTheory Finset
open scoped Interval

def rho(n:ℕ)(x:ℝ):ℝ:=((n:ℝ)+1)*(n+2)*x*(1-x)^n
def flux(n:ℕ)(x:ℝ):ℝ:=1-(1-x)^(n+1)*(1+((n:ℝ)+1)*x)
def regular(n:ℕ)(x:ℝ):ℝ:=(∑ j∈range (n+1),(1-x)^j)-((n:ℝ)+1)*(1-x)^(n+1)

lemma geom(x:ℝ)(m:ℕ):x*(∑j∈range m,(1-x)^j)=1-(1-x)^m:=by
 induction m with
 | zero=>simp
 | succ m ih=>
   rw [sum_range_succ,mul_add,ih,pow_succ];ring

theorem origin_regular(n:ℕ)(x:ℝ):x*regular n x=flux n x:=by
 rw [regular,mul_sub,geom];unfold flux;ring

theorem actual_flux_derivative(n:ℕ)(x:ℝ):HasDerivAt (flux n) (rho n x) x:=by
 have D:HasDerivAt (fun t:ℝ=>1-t) (-1) x:=by
   convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;> first | rfl | norm_num
 have E:=((D.pow (n+1)).mul (((hasDerivAt_id x).const_mul ((n:ℝ)+1)).const_add 1)).neg.const_add 1
 convert E using 1
 · funext t;rfl
 · simp only [rho,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,one_mul,id_eq,Pi.mul_apply,Pi.pow_apply]
   push_cast;ring

theorem actual_cumulative(n:ℕ)(x:ℝ):(∫ t in (0:ℝ)..x,rho n t)=flux n x:=by
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>actual_flux_derivative n t)
  (by apply Continuous.intervalIntegrable;unfold rho;fun_prop)]
 simp [flux]

theorem unit_charge(n:ℕ):(∫ t in (0:ℝ)..1,rho n t)=1:=by
 rw [actual_cumulative]
 simp [flux,Nat.succ_ne_zero]

lemma regular_continuous(n:ℕ):Continuous (regular n):=by
 unfold regular;fun_prop

lemma regular_differentiable(n:ℕ)(x:ℝ):DifferentiableAt ℝ (regular n) x:=by
 unfold regular;fun_prop

theorem actual_quotient(n:ℕ){x:ℝ}(hx:x≠0):regular n x=flux n x/x:=by
 apply (eq_div_iff hx).2
 rw [mul_comm,origin_regular]

@[simp] lemma regular_one(n:ℕ):regular n 1=1:=by
 unfold regular
 rw [sub_self,zero_pow (by omega: n+1≠0),mul_zero,sub_zero]
 have H:(∑ j∈range (n+1),(0:ℝ)^j)=(∑j∈range (n+1),if j=0 then 1 else 0):=by
   apply sum_congr rfl;intro j _
   by_cases hj:j=0 <;> simp [hj]
 rw [H];simp [Finset.sum_ite_eq']

#print axioms actual_cumulative
#print axioms origin_regular
end AdS5CFT4.Protected.GlobalCoulomb

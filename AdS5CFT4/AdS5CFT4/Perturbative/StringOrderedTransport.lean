import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic
/-! # Constructed nonautonomous path-ordered transport in a Banach space
Picard's ordered simplexes are evaluated as iterated proper integrals.
For any continuous generator (not small and not assumed mutually commuting),
the estimates on a finite worldsheet interval are factorial, not geometric. -/
noncomputable section
namespace AdS5CFT4.Perturbative.StringLax.Ordered
open Set MeasureTheory Filter Real
open scoped Interval Topology
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
abbrev Op (E:Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]:=E→L[ℝ]E
def term (B:ℝ→Op E) (v:E):ℕ→ℝ→E
  | 0,_=>v
  | n+1,x=>∫s in (0:ℝ)..x,B s (term B v n s)
theorem continuous_term {B:ℝ→Op E} (C:Continuous B) (v:E) (n:ℕ):Continuous (term B v n):=by
  induction n with
  | zero=>exact continuous_const
  | succ n I=>
    have H:=C.clm_apply I
    exact intervalIntegral.continuous_primitive (fun a b=>H.intervalIntegrable a b) _
def bound (K x:ℝ) (n:ℕ):ℝ:=(K*x)^n/n.factorial
theorem bound_nonneg {K x:ℝ} (K0:0≤K) (X:0≤x) (n:ℕ):0≤bound K x n:=by unfold bound;positivity
theorem bound_integral (K x:ℝ) (n:ℕ):
    (∫t in (0:ℝ)..x,K*bound K t n)=bound K x (n+1):=by
  have F (s:ℝ):K*bound K s n=(K^(n+1)/n.factorial)*s^n:=by
    unfold bound;rw [mul_pow,pow_succ];ring
  simp_rw [F];rw [intervalIntegral.integral_const_mul,integral_pow];unfold bound
  rw [Nat.factorial_succ,mul_pow];push_cast
  field_simp [show (n:ℝ)+1≠0 by positivity] <;>ring
theorem estimate {B:ℝ→Op E} {K R:ℝ} (K0:0≤K) (M:∀s∈Icc 0 R,‖B s‖≤K) (v:E)
    (n:ℕ) {x:ℝ} (X:x∈Icc 0 R):‖term B v n x‖≤‖v‖*bound K x n:=by
  induction n generalizing x with
  | zero=>simp [term,bound]
  | succ n I=>
    have P:Continuous (fun s:ℝ=>‖v‖*(K*bound K s n)):=by unfold bound;fun_prop
    calc
      _≤∫s in (0:ℝ)..x,‖v‖*(K*bound K s n):=by
        apply intervalIntegral.norm_integral_le_of_norm_le X.1 _ (P.intervalIntegrable _ _)
        apply ae_of_all;intro s h;have T:s∈Icc 0 R:=⟨h.1.le,h.2.trans X.2⟩
        calc ‖B s (term B v n s)‖≤‖B s‖*‖term B v n s‖:=(B s).le_opNorm _
             _≤K*(‖v‖*bound K s n):=mul_le_mul (M s T) (I T) (norm_nonneg _) K0
             _=‖v‖*(K*bound K s n):=by ring
      _=_:=by rw [intervalIntegral.integral_const_mul,bound_integral]
theorem uniform {B:ℝ→Op E} {K R:ℝ} (K0:0≤K) (M:∀s∈Icc 0 R,‖B s‖≤K) (v:E)
    (n:ℕ) {x:ℝ} (X:x∈Icc 0 R):‖term B v n x‖≤‖v‖*bound K R n:=by
  apply (estimate K0 M v n X).trans;unfold bound
  gcongr <;> first | exact mul_nonneg K0 X.1 | exact X.2
def T (B:ℝ→Op E) (v:E) (x:ℝ):E:=∑'n,term B v n x
theorem summable_bound (v:E) (K R:ℝ):Summable (fun n=>‖v‖*bound K R n):=
  (Real.summable_pow_div_factorial (K*R)).mul_left _
theorem sum {B:ℝ→Op E} {K R:ℝ} (K0:0≤K) (M:∀s∈Icc 0 R,‖B s‖≤K) (v:E) {x:ℝ} (X:x∈Icc 0 R):
    Summable (fun n=>term B v n x):=.of_norm_bounded (summable_bound v K R) (fun n=>uniform K0 M v n X)
theorem continuous_T {B:ℝ→Op E} (C:Continuous B) {K R:ℝ} (K0:0≤K)
    (M:∀s∈Icc 0 R,‖B s‖≤K) (v:E):ContinuousOn (T B v) (Icc 0 R):=by
  exact continuousOn_tsum (fun n=>(continuous_term C v n).continuousOn) (summable_bound v K R)
    (fun n _ h=>uniform K0 M v n h)
theorem picard {B:ℝ→Op E} (C:Continuous B) {K R:ℝ} (K0:0≤K)
    (M:∀s∈Icc 0 R,‖B s‖≤K) (v:E) {x:ℝ} (X:x∈Icc 0 R):
    T B v x=v+∫s in (0:ℝ)..x,B s (T B v s):=by
  have Ioc:∀s∈Ι (0:ℝ) x,s∈Icc 0 R:=by rw [uIoc_of_le X.1];intro s h;exact ⟨h.1.le,h.2.trans X.2⟩
  have Y:=intervalIntegral.hasSum_integral_of_dominated_convergence (a:=0) (b:=x) (μ:=volume)
    (F:=fun n s=>B s (term B v n s)) (f:=fun s=>B s (T B v s)) (fun n _=>K*(‖v‖*bound K R n))
    (fun n=>(C.clm_apply (continuous_term C v n)).aestronglyMeasurable)
    (fun n=>ae_of_all _ (fun s h=>((B s).le_opNorm _).trans (mul_le_mul (M s (Ioc s h))
      (uniform K0 M v n (Ioc s h)) (norm_nonneg _) K0)))
    (ae_of_all _ (fun _ _=>(summable_bound v K R).mul_left K)) intervalIntegrable_const
    (ae_of_all _ (fun s h=>(B s).hasSum ((sum K0 M v (Ioc s h)).hasSum)))
  change (∑'n,term B v n x)=_
  rw [(sum K0 M v X).tsum_eq_zero_add];exact congrArg (v+·) Y.tsum_eq
end AdS5CFT4.Perturbative.StringLax.Ordered
#print axioms AdS5CFT4.Perturbative.StringLax.Ordered.picard

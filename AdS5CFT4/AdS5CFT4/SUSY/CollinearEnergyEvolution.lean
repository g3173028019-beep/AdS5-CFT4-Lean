import AdS5CFT4.SUSY.CollinearTimelikeMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! # Inclusive Mellin moments and the selected leading-log energy evolution
The summed real-emission kernel is exactly 2/[x(1−x)] from the
Grassmann state cut. The energy-weighted virtual term fixes the
regular inclusive spin-J integral to −2 H_{J−2}. Combined with the
a/2 cut prefactor, the J=3 channel evolves with exponent a at LL.
This is not a statement of finite-coupling full EEC. -/
open Real Finset MeasureTheory
noncomputable section
namespace AdS5CFT4.SUSY.Timelike
def powerSum(n:ℕ)(x:ℝ):ℝ:=∑i∈range n,x^i
theorem geom(n:ℕ)(x:ℝ):(1-x)*powerSum n x=1-x^n:=by
  induction n with
  | zero=>simp [powerSum]
  | succ n h=>unfold powerSum at *;rw [sum_range_succ,mul_add,h,pow_succ];ring
def harmonic(n:ℕ):ℝ:=∑i∈range n,1/(i+1:ℝ)
theorem inclusiveMoment(k:Fin 3)(n:ℕ):
    (∫x in (0:ℝ)..1,-2*powerSum n x)= -2*harmonic n:=by
  unfold powerSum harmonic;rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (f:=fun (i:ℕ) (x:ℝ)↦x^i) (fun i _↦(by fun_prop:Continuous (fun x:ℝ↦x^i)).intervalIntegrable _ _)]
  simp_rw [integral_pow]
  congr 1;apply sum_congr rfl;intro i _;simp
theorem splitMoment(k:Fin 3)(n:ℕ){x:ℝ}(h:0<x)(h1:x<1):
    (x^(n+1)*(∑c,channel k c x)-2*x)/(x*(1-x))= -2*powerSum n x:=by
  rw [inclusive,div_eq_iff (mul_ne_zero h.ne' (sub_pos.mpr h1).ne'),pow_succ]
  linear_combination (norm:=ring_nf) 2*x*geom n x
def cumulative(a z:ℝ):=z^a/4
def density(a z:ℝ):=a*z^(a-1)/4
theorem derivative(a:ℝ){z:ℝ}(h:0<z):HasDerivAt (cumulative a) (density a z) z:=by
  change HasDerivAt (fun t:ℝ↦t^a/4) (a*z^(a-1)/4) z
  simpa [mul_comm] using (Real.hasDerivAt_rpow_const (x:=z) (p:=a) (Or.inl h.ne')).div_const 4
theorem energy_initial(a:ℝ):cumulative a 1=1/4:=by simp [cumulative]
theorem exponent(a z:ℝ):z*density a z=a*cumulative a z ∨ z≤0:=by
  by_cases H:0<z
  · left;unfold cumulative density
    have T:z^(a-1)*z=z^a:=by calc
      _=z^(a-1)*z^(1:ℝ):=by rw [Real.rpow_one]
      _=z^a:=by rw [←Real.rpow_add H];congr 1;ring
    rw [show z*(a*z^(a-1)/4)=a*(z^(a-1)*z)/4 by ring,T];ring
  · exact Or.inr (le_of_not_gt H)
theorem normalized {a z:ℝ}(H:0<a)(Z:0<z):
    (∫t in (0:ℝ)..z,density a t)=cumulative a z:=by
  unfold density cumulative
  rw [show (fun t:ℝ↦a*t^(a-1)/4)=(fun t↦(a/4)*t^(a-1)) by ext t;ring,intervalIntegral.integral_const_mul,integral_rpow (Or.inl (by linarith : -1<a-1))]
  rw [show a-1+1=a by ring,Real.zero_rpow H.ne'];field_simp [H.ne'] <;>ring
#print axioms inclusiveMoment
#print axioms splitMoment
#print axioms derivative
#print axioms normalized
end AdS5CFT4.SUSY.Timelike

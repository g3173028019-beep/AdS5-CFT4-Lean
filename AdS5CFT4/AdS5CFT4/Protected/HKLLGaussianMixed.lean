import AdS5CFT4.Protected.HKLLGaussianLinear
import Mathlib.Tactic.LinearCombination

/-! Actual arbitrary finite-dimensional complex-Gaussian mixed
linear moments. This is the portable common mathematics needed
for complexified Cartesian plane waves, with all odd moments
zero by the measured holomorphic/antiholomorphic Gram. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open AdS5CFT4.Protected.WickReal.Frame
open AdS5CFT4.Protected.Gaussian (inner ensemble integrable_pair)
open MvPolynomial Finset MeasureTheory
open scoped BigOperators Classical ComplexConjugate
variable {ι:Type*}[Fintype ι]
def field(a:ι→ℂ)(x:ι→ℂ):ℂ:=∑i,a i*x i
def mixed(a b:ι→ℂ)(x:ι→ℂ):ℂ:=field a x+conj (field b x)
lemma creation_eval(a x:ι→ℂ):eval x (creation a)=field a x:=by simp [creation,field]
lemma pair_integrable(a b:ι→ℂ)(m n:ℕ):
    Integrable (fun x=>field a x^m*conj (field b x)^n) (ensemble ι):=by
  have H:=integrable_pair (creation b^n) (creation a^m)
  simpa only [map_pow,creation_eval,mul_comm] using H
lemma pair_read(a b:ι→ℂ)(m n:ℕ):
    (∫x,field a x^m*conj (field b x)^n ∂ensemble ι)=
      if m=n then (m.factorial:ℂ)*pairing b a^m else 0:=by
  have H:=measured_linear_powers b a n m
  unfold AdS5CFT4.Protected.Gaussian.inner at H
  simp only [map_pow,creation_eval] at H
  have E:(fun x:ι→ℂ=>field a x^m*conj (field b x)^n)=fun x=>conj (field b x)^n*field a x^m:=by ext x;ring
  rw [E,H]
  by_cases S:m=n <;>simp [S,eq_comm]
lemma mixed_expansion(a b:ι→ℂ)(n:ℕ):
    (∫x,mixed a b x^n ∂ensemble ι)=∑j∈range (n+1),(n.choose j:ℂ)*(if j=n-j then (j.factorial:ℂ)*pairing b a^j else 0):=by
  have E(x:ι→ℂ):mixed a b x^n=∑j∈range (n+1),(n.choose j:ℂ)*(field a x^j*conj (field b x)^(n-j)):=by
    unfold mixed
    rw [add_pow]
    apply sum_congr rfl;intro j hj;ring
  simp_rw [E]
  rw [integral_finsetSum _ (fun j _=>(pair_integrable a b j (n-j)).const_mul _)]
  simp_rw [integral_const_mul,pair_read]
theorem actual_even_mixed(a b:ι→ℂ)(m:ℕ):
    (∫x,mixed a b x^(2*m) ∂ensemble ι)=((2*m).factorial:ℂ)/(m.factorial:ℂ)*pairing b a^m:=by
  rw [mixed_expansion,sum_eq_single m]
  · rw [show 2*m-m=m by omega,if_pos rfl]
    have H:=Nat.choose_mul_factorial_mul_factorial (n:=2*m) (k:=m) (by omega)
    rw [show 2*m-m=m by omega] at H
    have J:((2*m).choose m:ℂ)*(m.factorial:ℂ)*(m.factorial:ℂ)=((2*m).factorial:ℂ):=by exact_mod_cast H
    have F:(m.factorial:ℂ)≠0:=by positivity
    field_simp [F]
    linear_combination pairing b a^m*J
  · intro j hj neq
    have H:j≠2*m-j:=by have Q:=mem_range.mp hj;omega
    simp [H]
  · intro H; exact (H (mem_range.mpr (by omega))).elim
theorem actual_odd_mixed(a b:ι→ℂ)(m:ℕ):
    (∫x,mixed a b x^(2*m+1) ∂ensemble ι)=0:=by
  rw [mixed_expansion]
  apply sum_eq_zero
  intro j hj
  have H:j≠2*m+1-j:=by have Q:=mem_range.mp hj;omega
  simp [H]
#print axioms actual_even_mixed
#print axioms actual_odd_mixed
end AdS5CFT4.Protected.HKLL

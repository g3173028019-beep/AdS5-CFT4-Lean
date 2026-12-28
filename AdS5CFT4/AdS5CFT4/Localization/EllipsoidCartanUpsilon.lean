import AdS5CFT4.Localization.EllipsoidFiniteUpsilon
import AdS5CFT4.Localization.EllipsoidRenormalizedModes
import Mathlib.Analysis.Calculus.Deriv.Mul
/-! # Actual Cartan Upsilon derivative, including the one missing zero mode
Using the very same finite complex Upsilon product, separate its
unique vanishing factor at x=0. Its actual derivative at zero,
divided by the true tuned-mass hyper value at x=b, is the
cleaned lattice quotient. This verifies the Cartan part rather
than silently discarding its squashing-dependent derivative.
-/
open Complex Finset
noncomputable section
namespace AdS5CFT4.Localization.EllipsoidCartanUpsilon
open EllipsoidModeCancellation EllipsoidFiniteUpsilon EllipsoidRenormalizedModes

def lattice(M K:ℕ):Finset (ℕ×ℕ):=(range M).product (range K)
def rest(b:ℝ)(M K:ℕ)(x:ℂ):ℂ:=((Q b:ℂ)-x)*∏p∈(lattice M K).erase (0,0),factor b x p.1 p.2

theorem product_lattice(b:ℝ)(M K:ℕ)(x:ℂ):
    upsilon b M K x=∏p∈lattice M K,factor b x p.1 p.2:=by
  unfold upsilon lattice
  exact (Finset.prod_product (range M) (range K) (fun p:ℕ×ℕ ↦factor b x p.1 p.2)).symm

theorem zero_in {M K:ℕ}(M0:0<M)(K0:0<K):(0,0)∈lattice M K:=by simp [lattice,M0,K0]

theorem separated {M K:ℕ}(M0:0<M)(K0:0<K)(b:ℝ)(x:ℂ):
    upsilon b M K x=x*rest b M K x:=by
  rw [product_lattice,←prod_erase_mul _ _ (zero_in M0 K0)]
  unfold rest factor level
  push_cast
  simp only [Nat.cast_zero,zero_mul,zero_div,zero_add,add_zero]
  ring

theorem rest_diff (b:ℝ)(M K:ℕ):Differentiable ℂ (rest b M K):=by
  unfold rest factor
  fun_prop

theorem actual_derivative {M K:ℕ}(M0:0<M)(K0:0<K)(b:ℝ):
    deriv (upsilon b M K) 0=rest b M K 0:=by
  have H:upsilon b M K=fun x ↦x*rest b M K x:=funext (separated M0 K0 b)
  rw [H]
  have T:=(hasDerivAt_id' (0:ℂ)).mul ((rest_diff b M K 0).hasDerivAt)
  change deriv ((fun x:ℂ ↦x)*rest b M K) 0=rest b M K 0
  simpa using T.deriv

theorem numerator {b:ℝ}(B:0<b){M K:ℕ}(M0:0<M)(K0:0<K):
    rest b M K 0=(∏p∈lattice M K,
      (clean b p.1 p.2*clean b (p.1+1) (p.2+1):ℝ):ℂ):=by
  push_cast
  rw [←prod_erase_mul _ _ (zero_in M0 K0)]
  unfold rest
  have H(p:ℕ×ℕ)(P:p∈(lattice M K).erase (0,0)):
      factor b 0 p.1 p.2=(clean b p.1 p.2:ℂ)*(clean b (p.1+1) (p.2+1):ℂ):=by
    have R:¬(p.1=0 ∧ p.2=0):=by intro T;exact (ne_of_mem_erase P) (Prod.ext T.1 T.2)
    unfold factor clean
    rw [if_neg R,if_neg (by omega : ¬(p.1+1=0 ∧ p.2+1=0)),(mode_shifts b p.1 p.2).2.2]
    push_cast
    simp [Q]
  have E:(∏p∈(lattice M K).erase (0,0),factor b 0 p.1 p.2)=
      ∏p∈(lattice M K).erase (0,0),(clean b p.1 p.2:ℂ)*(clean b (p.1+1) (p.2+1):ℂ):=
    prod_congr rfl H
  rw [E]
  simp [clean,level,Q]
  ring

theorem denominator(b:ℝ)(M K:ℕ):
    upsilon b M K (b:ℂ)=∏p∈lattice M K,(clean b (p.1+1) p.2*clean b p.1 (p.2+1):ℝ):=by
  rw [product_lattice]
  push_cast
  apply prod_congr rfl
  intro p _
  unfold factor clean
  rw [if_neg (by omega : ¬(p.1+1=0 ∧ p.2=0)),if_neg (by omega : ¬(p.1=0 ∧ p.2+1=0)),
    (mode_shifts b p.1 p.2).1,(mode_shifts b p.1 p.2).2.1]
  unfold Q
  push_cast
  ring

theorem actual_cartan {b:ℝ}(B:0<b){M K:ℕ}(M0:0<M)(K0:0<K):
    deriv (upsilon b M K) 0/upsilon b M K (b:ℂ)=(detCartan b M K:ℂ):=by
  rw [actual_derivative M0 K0,numerator B M0 K0,denominator]
  push_cast
  rw [←prod_div_distrib]
  unfold detCartan lattice
  push_cast
  exact Finset.prod_product (range M) (range K) (fun p:ℕ×ℕ ↦(clean b p.1 p.2:ℂ)*(clean b (p.1+1) (p.2+1):ℂ)/((clean b (p.1+1) p.2:ℂ)*(clean b p.1 (p.2+1):ℂ)))

#print axioms actual_derivative
#print axioms actual_cartan
end AdS5CFT4.Localization.EllipsoidCartanUpsilon

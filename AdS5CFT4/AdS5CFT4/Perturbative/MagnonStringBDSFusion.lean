import AdS5CFT4.Perturbative.MagnonStringExterior
import Mathlib.Algebra.BigOperators.Intervals
/-! # Rational BDS bound-state fusion from the constituent poles.
For real distinct centres v,w, the Q×R physical constituent factors
have nonzero denominators. Reverse one of the two strings (a permutation
of its elementary rapidities). The true product then telescopes to the
fused two-factor-per-link expression, retaining the endpoint simple
factors and the repeated interior factors, not imposing a bound-state
S-matrix formula independently. This is the scalar rational factor of
the asymptotic S-matrix; polarizations and dressing are separate. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonString
open Complex Finset
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
def constituentU(v:ℝ)(Q j:ℕ):ℂ:=(stringU v Q j+stringU v Q (j+1))/2
def elementary(u w:ℂ):ℂ:=(u-w+I)/(u-w-I)
def kernel(v w:ℝ)(Q R k:ℕ):ℂ:=(v-w:ℝ)+I*(((Q:ℂ)+(R:ℂ))/2-(k:ℂ))
theorem constituent_actual(v:ℝ)(Q j:ℕ):
    constituentU v Q j=(v:ℂ)+I*((Q:ℂ)/2-(j:ℂ)-1/2):=by
  unfold constituentU stringU;push_cast;ring
theorem reversed_constituent(w:ℝ)(R k:ℕ)(K:k<R):
    constituentU w R (R-1-k)=(w:ℂ)-I*((R:ℂ)/2-(k:ℂ)-1/2):=by
  rw [constituent_actual,Nat.cast_sub (by omega: k≤R-1),Nat.cast_sub (by omega:1≤R)]
  push_cast;ring
theorem kernel_ne(v w:ℝ)(H:v≠w)(Q R k:ℕ):kernel v w Q R k≠0:=by
  intro E
  have J:=congrArg Complex.re E
  simp [kernel,Complex.add_re,Complex.mul_re,Complex.sub_im,Complex.div_im] at J
  exact H (sub_eq_zero.mp J)
theorem elementary_reversed(v w:ℝ)(Q R j k:ℕ)(K:k<R):
    elementary (constituentU v Q j) (constituentU w R (R-1-k))=
      kernel v w Q R (j+k)/kernel v w Q R (j+k+2):=by
  rw [constituent_actual,reversed_constituent w R k K]
  unfold elementary kernel
  push_cast
  congr 1 <;>ring
theorem two_step_product(f:ℕ→ℂ)(F:∀j,f j≠0)(Q k:ℕ):
    (∏ j∈range Q,f (j+k)/f (j+k+2))=f k*f (k+1)/(f (Q+k)*f (Q+k+1)):=by
  induction Q with
  | zero=>simp [F]
  | succ Q ih=>
    rw [prod_range_succ,ih]
    have A:Q+1+k=Q+k+1:=by omega
    have B:Q+k+1+1=Q+k+2:=by omega
    rw [A,B]
    field_simp [F]
theorem actual_fused(v w:ℝ)(H:v≠w)(Q R:ℕ):
    (∏ j∈range Q,∏ k∈range R,elementary (constituentU v Q j) (constituentU w R k))=
    ∏ k∈range R,kernel v w Q R k*kernel v w Q R (k+1)/
      (kernel v w Q R (Q+k)*kernel v w Q R (Q+k+1)):=by
  calc
    _=(∏ j∈range Q,∏ k∈range R,elementary (constituentU v Q j) (constituentU w R (R-1-k))):=by
      apply prod_congr rfl
      intro j _
      symm
      exact prod_range_reflect (fun k:ℕ=>elementary (constituentU v Q j) (constituentU w R k)) R
    _=(∏ k∈range R,∏ j∈range Q,kernel v w Q R (j+k)/kernel v w Q R (j+k+2)):=by
      rw [prod_comm]
      apply prod_congr rfl
      intro k K
      apply prod_congr rfl
      intro j _
      exact elementary_reversed v w Q R j k (mem_range.mp K)
    _=_:=by
      apply prod_congr rfl
      intro k _
      exact two_step_product _ (kernel_ne v w H Q R) Q k
theorem fundamental_fused(v w:ℝ)(H:v≠w)(Q:ℕ):
    (∏ j∈range Q,elementary (constituentU v Q j) (constituentU w 1 0))=
      kernel v w Q 1 0*kernel v w Q 1 1/(kernel v w Q 1 Q*kernel v w Q 1 (Q+1)):=by
  simpa using actual_fused v w H Q 1
end AdS5CFT4.Perturbative.MagnonString
#print axioms AdS5CFT4.Perturbative.MagnonString.actual_fused

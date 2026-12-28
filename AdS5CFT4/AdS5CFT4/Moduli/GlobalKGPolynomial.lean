import AdS4CFT3.GlobalSpectrum
import Mathlib.Analysis.Calculus.Deriv.Polynomial
/-! Genuine normalized Jacobi polynomials for the AdS5 radial
problem: C=ℓ+2, A=−n, B=Δ+ℓ+n. The 4/3 GlobalSpectrum file
contains independent generic hypergeometric recurrence/operator
lemmas; reuse those exact mathematics, NOT its d=3 spatial
coefficients C=ℓ+3/2 or its Δ(Δ−3) mass. For standard Δ≥2 all
leading coefficients and normalization are nondegenerate. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Polynomial
open AdS4CFT3.GlobalSpectrum (coeff coeff_zero coeff_succ coeff_tail_zero coefficient_equation
  coefficient_nonzero truncPoly truncPoly_coeff hyperOp hyperOp_zero_iff)
open scoped Polynomial BigOperators

def omega(Δ:ℝ)(l n:ℕ):ℝ:=Δ+l+2*n
def eigen(Δ:ℝ)(l n:ℕ):ℝ:=(n:ℝ)*(Δ+l+n)

def poly(Δ:ℝ)(l n:ℕ):ℝ[X]:=truncPoly (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+2) n

theorem mode_coeff (Δ:ℝ)(l n j:ℕ):
    (poly Δ l n).coeff j=coeff (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+2) j:=by
  rw [poly,truncPoly_coeff]
  split_ifs with h
  · rfl
  · have hz:coeff (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+2) (n+1)=0:=by simp [coeff_succ]
    have h':n+1≤j:=by omega
    rw [←Nat.add_sub_of_le h',coeff_tail_zero _ _ _ hz]

theorem normalized_mode (Δ:ℝ)(l n:ℕ):(poly Δ l n).coeff 0=1:=by
  rw [mode_coeff,coeff_zero]

theorem exact_polynomial_degree {Δ:ℝ}(hp:0<Δ)(l n:ℕ):
    (poly Δ l n).coeff n≠0 ∧ ∀j>n,(poly Δ l n).coeff j=0:=by
  constructor
  · rw [mode_coeff]
    apply coefficient_nonzero (by positivity) n
    · intro j h
      have hj:(j:ℝ)<n:=by exact_mod_cast h
      linarith
    · intro j h;positivity
  · intro j h
    rw [poly,truncPoly_coeff,if_neg (not_le.mpr h)]

theorem jacobi_polynomial_ODE (Δ:ℝ)(l n:ℕ):
    hyperOp (-(n:ℝ)) (Δ+l+n) ((l:ℝ)+2) (poly Δ l n)=0:=by
  rw [hyperOp_zero_iff]
  intro j
  rw [mode_coeff,mode_coeff]
  exact coefficient_equation _ _ _ (by positivity) _

theorem jacobi_actual_eval (Δ:ℝ)(l n:ℕ)(x:ℝ):
    x*(1-x)*(poly Δ l n).derivative.derivative.eval x+
      ((l:ℝ)+2-((l:ℝ)+Δ+1)*x)*(poly Δ l n).derivative.eval x+
      eigen Δ l n*(poly Δ l n).eval x=0:=by
  have h:=congrArg (eval x) (jacobi_polynomial_ODE Δ l n)
  unfold hyperOp at h
  simp only [eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_zero] at h
  unfold eigen
  linear_combination h

/-- Among normalized polynomial radial factors with exact degree n
and positive-energy numerator B, the actual differential equation
can hold only at the stated quantized frequency. No claim that an
arbitrary nonpolynomial global distribution has been classified. -/
theorem polynomial_quantization {Δ w:ℝ}(l n:ℕ)(p:ℝ[X])
    (hp:p.coeff n≠0)(ht:p.coeff (n+1)=0)
    (bp:0<(Δ+l+w)/2)
    (h:hyperOp ((Δ+l-w)/2) ((Δ+l+w)/2) ((l:ℝ)+2) p=0):
    w=omega Δ l n:=by
  have e:=(hyperOp_zero_iff _ _ _ p).mp h n
  rw [ht,mul_zero] at e
  have z: (Δ+l-w)/2+n=0:=by
    rcases mul_eq_zero.mp e.symm with h1|h2
    · rcases mul_eq_zero.mp h1 with h3|h4
      · exact h3
      · exfalso
        have q:0<(Δ+l+w)/2+(n:ℝ):=by positivity
        exact q.ne' h4
    · exact (hp h2).elim
  unfold omega
  linarith

/-- General derivative-shift identity for the actual normalized Gauss
coefficient recurrence, obtained by its uniqueness. -/
theorem coeff_deriv_shift(a b c:ℝ)(cp:0<c)(j:ℕ):
    coeff a b c (j+1)*(j+1)=a*b/c*coeff (a+1) (b+1) (c+1) j:=by
  induction j with
  | zero => simp [coeff_succ,coeff_zero]
  | succ j ih =>
    have e:=coefficient_equation a b c cp (j+1)
    have e':=coefficient_equation (a+1) (b+1) (c+1) (by positivity) j
    push_cast at e ⊢
    apply mul_left_cancel₀ (show ((j:ℝ)+1)*(c+1+j)≠0 by positivity)
    linear_combination ((j:ℝ)+1)*e+(a+1+j)*(b+1+j)*ih-a*b/c*e'

/-- Derivative of all degree-n+1 physical Jacobi polynomials. -/
theorem derivative_shift (Δ:ℝ)(l n:ℕ):
    (poly Δ l (n+1)).derivative=
      C (-eigen Δ l (n+1)/((l:ℝ)+2))*poly (Δ+1) (l+1) n:=by
  ext j
  rw [coeff_derivative,coeff_C_mul,mode_coeff,mode_coeff]
  have h:=coeff_deriv_shift (-((n:ℝ)+1)) (Δ+l+n+1) ((l:ℝ)+2) (by positivity) j
  unfold eigen
  push_cast
  rw [show Δ+l+((n:ℝ)+1)=Δ+l+n+1 by ring]
  rw [h,show -((n:ℝ)+1)+1= -(n:ℝ) by ring,
    show Δ+l+n+1+1=Δ+1+(l+1)+n by ring,
    show (l:ℝ)+2+1=(l+1)+2 by ring]
  ring

#print axioms exact_polynomial_degree
#print axioms jacobi_actual_eval
#print axioms polynomial_quantization
#print axioms derivative_shift
end AdS5CFT4.Moduli.GlobalKG

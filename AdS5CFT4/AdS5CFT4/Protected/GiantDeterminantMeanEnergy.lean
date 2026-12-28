import AdS5CFT4.Protected.GiantDeterminantPairNorm
import AdS5CFT4.Protected.GiantDeterminantRayleigh
/-! The exact coefficient is a Rayleigh quotient of a non-eigenstate:
the determinant and quadratic trace are both independently protected,
but their product has a strictly positive one-loop numerator for N≥2.
The physical anomalous dilatation prefactor is external to H. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open Finset Matrix MvPolynomial
open AdS5CFT4.Perturbative
open scoped Classical ComplexConjugate
theorem actual_mean(n:ℕ):
 (Gaussian.inner (oneLoop (pairState (n+1))) (pairState (n+1))).re/
  (Gaussian.inner (pairState (n+1)) (pairState (n+1))).re=
 4*(1-1/((n:ℝ)+1)^2):=by
 rw [numerator,denominator]
 simp only [Nat.cast_add,Nat.cast_one,Complex.add_re,Complex.mul_re,Complex.sub_re,
   Complex.natCast_re,Complex.natCast_im,Complex.one_re,Complex.one_im,
   pow_two]
 norm_num
 have H:(0:ℝ)<(n+1).factorial:=by exact_mod_cast Nat.factorial_pos _
 have K:(0:ℝ)<(n:ℝ)+1:=by positivity
 field_simp
 ring

def identityValues(N:ℕ):Coord (Fin N)→ℂ:=fun e=>(1:Matrix (Fin N) (Fin N) ℂ) e.2.1 e.2.2

lemma identity_X(N:ℕ):
 (eval (identityValues N)).mapMatrix (Xmat N)=1:=by
 apply Matrix.ext
 intro i j
 simp [identityValues,Xmat,letter]
lemma identity_Z(N:ℕ):
 (eval (identityValues N)).mapMatrix (Zmat N)=1:=by
 apply Matrix.ext
 intro i j
 simp [identityValues,Zmat,letter]

lemma identity_pair(N:ℕ):eval (identityValues N) (pairState N)=(N:ℂ):=by
 rw [pairState,pair_trace,giant,map_mul,RingHom.map_det,identity_Z,Matrix.det_one,one_mul]
 rw [AddMonoidHom.map_trace]
 change ((eval (identityValues N)).mapMatrix (Xmat N*Xmat N)).trace=_
 rw [map_mul,identity_X,mul_one]
 simp

lemma identity_join(N:ℕ):eval (identityValues N) (joined N)=(N:ℂ):=by
 unfold joined
 rw [AddMonoidHom.map_trace]
 change ((eval (identityValues N)).mapMatrix (Zmat N*Xmat N*(Zmat N).adjugate*Xmat N)).trace=_
 rw [map_mul,map_mul,map_mul,RingHom.map_adjugate,identity_X,identity_Z,Matrix.adjugate_one]
 simp

theorem not_eigen(n:ℕ)(h:0<n):
 ¬∃c:ℂ,oneLoop (pairState (n+1))=C c*pairState (n+1):=by
 rintro ⟨c,hc⟩
 have E:=congrArg (eval (identityValues (n+1))) hc
 rw [actual_giant_pair_join,map_mul,map_sub,identity_pair,identity_join,sub_self,mul_zero,map_mul,eval_C,identity_pair] at E
 have C0:c=0:=(mul_eq_zero.mp E.symm).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
 rw [C0,map_zero,zero_mul] at hc
 have H:=numerator n
 rw [hc] at H
 simp [Gaussian.inner_coeff] at H
 have P:(0:ℝ)< ((n+1:ℕ):ℝ)^2-1:=by
  have B:(1:ℝ)≤n:=by exact_mod_cast h
  push_cast
  nlinarith [sq_nonneg ((n:ℝ)-1)]
 have Q:(0:ℝ)<((n+1).factorial:ℝ):=by positivity
 rcases H with H|H
 · have R:=congrArg Complex.re H
   simp [pow_two,Complex.mul_re] at R
   push_cast at P
   nlinarith
 · exact Nat.factorial_ne_zero _ H

#print axioms actual_mean
#print axioms not_eigen
end AdS5CFT4.Protected.GiantLoop

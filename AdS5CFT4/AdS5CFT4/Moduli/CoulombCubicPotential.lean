import AdS5CFT4.Moduli.CoulombHessian
/-! Original finite-N SYM scalar interactions about an arbitrary
commuting Hermitian vacuum. Extract the exact cubic and quartic
coefficients of the physical potential on the same affine field
curve whose actual root masses were previously proved. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombInteraction
open Matrix Finset
open scoped BigOperators Matrix
def pairRe (u v:ℂ):ℝ:=u.re*v.re+u.im*v.im
def matrixCross {N:ℕ}(A B:Color N):ℝ:=∑a:Fin N,∑b:Fin N,pairRe (A b a) (B b a)
def rawCubic {N:ℕ}(x:Positions N)(Y:Scalars N):ℝ:=
    ∑I:Fin 6,∑J:Fin 6,matrixCross (linearBracket x Y I J) (bracket (Y I) (Y J))
def cubicCoefficient {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N):ℝ:=
    (4*g^2)⁻¹*2*rawCubic x Y
theorem true_normSq_shift (u v:ℂ)(t:ℝ):
    Complex.normSq (u+(t:ℂ)*v)=
      Complex.normSq u+2*t*pairRe u v+t^2*Complex.normSq v:=by
  simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pairRe]
  ring
theorem true_matrix_cross {N:ℕ}(A B:Color N)(t:ℝ):
    frobeniusSq (A+(t:ℂ)•B)=
      frobeniusSq A+2*t*matrixCross A B+t^2*frobeniusSq B:=by
  unfold frobeniusSq matrixCross
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,true_normSq_shift,sum_add_distrib,←mul_sum]
theorem actual_potential_polynomial {N:ℕ}(g:ℝ)(x:Positions N){Y:Scalars N}
    (hY:HermitianScalars Y)(t:ℝ):
    scalarPotential g (shiftedScalars x Y t)=
      t^2*quadraticCoefficient g x Y+t^3*cubicCoefficient g x Y+t^4*scalarPotential g Y:=by
  rw [scalarPotential_shift_exact g x hY t,scalarPotential_eq_HS g hY]
  unfold residualCoefficient quadraticCoefficient cubicCoefficient rawCubic
  simp only [true_matrix_cross,sum_add_distrib,←mul_sum]
  ring
theorem original_cubic_if_residual {N:ℕ}(g:ℝ)(x:Positions N)(Y:Scalars N)(t:ℝ):
    residualCoefficient g x Y t=quadraticCoefficient g x Y+
      t*cubicCoefficient g x Y+t^2*((4*g^2)⁻¹*∑I:Fin 6,∑J:Fin 6,frobeniusSq (bracket (Y I) (Y J))):=by
  unfold residualCoefficient quadraticCoefficient cubicCoefficient rawCubic
  simp only [true_matrix_cross,sum_add_distrib,←mul_sum]
  ring
theorem pairRe_sum {ι:Type*}(s:Finset ι)(u:ℂ)(v:ι→ℂ):
    pairRe u (∑i∈s,v i)=∑i∈s,pairRe u (v i):=by
  unfold pairRe
  rw [Complex.re_sum,Complex.im_sum,mul_sum,mul_sum,sum_add_distrib]
theorem original_bracket_entries {N:ℕ}(U V:Color N)(a b:Fin N):
    bracket U V a b=∑c:Fin N,(U a c*V c b-V a c*U c b):=by
  unfold bracket
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,sum_sub_distrib]
/-- Literal cubic vertex on the closed color paths in the original
matrix action. The factor linear in the displacement uses the
same physical vacuum coordinates as the Hessian and W mass. -/
theorem actual_root_cubic {N:ℕ}(x:Positions N)(Y:Scalars N):
    rawCubic x Y=∑I:Fin 6,∑J:Fin 6,∑a:Fin N,∑b:Fin N,∑c:Fin N,
      pairRe ((displacement x b a I:ℂ)*Y J b a-(displacement x b a J:ℂ)*Y I b a)
        (Y I b c*Y J c a-Y J b c*Y I c a):=by
  unfold rawCubic matrixCross
  simp_rw [linearBracket_entry,original_bracket_entries,pairRe_sum]
#print axioms actual_potential_polynomial
#print axioms actual_root_cubic
end AdS5CFT4.Moduli.CoulombInteraction

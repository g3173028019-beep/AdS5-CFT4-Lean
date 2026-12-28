import AdS5CFT4.Protected.KonishiSingletMeasured
import AdS5CFT4.Perturbative.SO6FiniteLengthTwo

/-! The nonprotected operator in the measured Konishi three-point is
the same singlet on which the independently derived finite-matrix
one-loop SO(6) dilatation operator acts. Evaluate its original
unconstrained polynomial in the actual six traceless matrix fields.
The loop prefactor gYM²/(16π²) remains the physical perturbative input
of the earlier independent scalar interaction derivation. -/
noncomputable section
namespace AdS5CFT4.Protected.KonishiVertex
open MvPolynomial Finset OneBridge Matrix KK.Polarization
open AdS5CFT4.Perturbative.SO6.Gauss (Q field tr word scalarLengthTwoOperator konishi_actual_finite_color)
open scoped Classical
variable {N:ℕ}

def physicalField(z:Axis×Edge N→ℂ)(i:Axis):Mat N:=tracelessPart (readMatrix N (fun e=>z (i,e)))
def physicalEval(z:Axis×Edge N→ℂ):Q (Fin N)→ₐ[ℂ]ℂ:=aeval (fun e=>physicalField z e.1 e.2.1 e.2.2)

lemma field_zero(hN:0<N)(z:Axis×Edge N→ℂ)(i:Axis):
 physicalEval z (field i).trace=0:=by
 unfold Matrix.trace
 simp only [map_sum,Matrix.diag_apply,field,physicalEval,aeval_X]
 exact tracelessPart_trace hN.ne' _

lemma physical_quad(z:Axis×Edge N→ℂ)(i:Axis):
 physicalEval z (tr [i,i])=Matrix.trace ((physicalField z i)^2):=by
 rw [pow_two]
 simp [tr,word,field,Matrix.trace,Matrix.mul_apply,physicalEval]

theorem actual_same_konishi(z:Axis×Edge N→ℂ):
 physicalEval z (∑i:Axis,tr [i,i])=eval z (konishi N):=by
 rw [map_sum,literal_konishi]
 simp_rw [physical_quad,physicalField]

def firstGamma(g:ℝ)(N:ℕ):ℝ:=3*g*N/(4*Real.pi^2)
theorem actual_one_loop_eigen(hN:0<N)(z:Axis×Edge N→ℂ)(g:ℝ):
 ((g/(16*Real.pi^2):ℝ):ℂ)*physicalEval z (∑i:Axis,scalarLengthTwoOperator (tr [i,i]))=
 (firstGamma g N:ℂ)*eval z (konishi N):=by
 have H:=konishi_actual_finite_color (physicalEval z).toRingHom (field_zero hN z)
 change physicalEval z (∑i:Axis,scalarLengthTwoOperator (tr [i,i]))=12*(Fintype.card (Fin N):ℂ)*physicalEval z (∑i:Axis,tr [i,i]) at H
 rw [H,actual_same_konishi,Fintype.card_fin,firstGamma]
 push_cast
 ring

#print axioms actual_same_konishi
#print axioms actual_one_loop_eigen
end AdS5CFT4.Protected.KonishiVertex

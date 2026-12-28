import AdS5CFT4.Protected.NonextremalOneBridge

/-! General spectator-polynomial trace bridge on the same original
product Gaussian. Unlike a formal Wick substitution, the proof
establishes joint absolute integrability for every polynomial
matrix A(z), B(z) before integrating over the independent X. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset MeasureTheory
open scoped ComplexConjugate Classical
variable {N:ℕ}
abbrev PM(N:ℕ):=Matrix (Fin N) (Fin N) (MvPolynomial (ZLabel N) ℂ)

def jointPolyDensity (L:MvPolynomial (ZLabel N) ℂ)(A B:PM N)(w:Joint N):ℂ:=
 conj (eval w.1 L)*Matrix.trace (readMatrix N w.2*(eval w.1).mapMatrix A)*
 Matrix.trace ((readMatrix N w.2)ᴴ*(eval w.1).mapMatrix B)
def jointTerm (L:MvPolynomial (ZLabel N) ℂ)(A B:PM N)(e f:Edge N)(z:ZLabel N→ℂ):ℂ:=
 conj (eval z L)*eval z (A e.2 e.1*B f.1 f.2)

lemma joint_poly_expand(L:MvPolynomial (ZLabel N) ℂ)(A B:PM N)(w:Joint N):
 jointPolyDensity L A B w=∑e:Edge N,∑f:Edge N,jointTerm L A B e f w.1*xComponent e f w.2:=by
 have E:Matrix.trace (readMatrix N w.2*(eval w.1).mapMatrix A)=∑e:Edge N,w.2 e*eval w.1 (A e.2 e.1):=by
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,readMatrix,Fintype.sum_prod_type]
 have F:Matrix.trace ((readMatrix N w.2)ᴴ*(eval w.1).mapMatrix B)=∑e:Edge N,conj (w.2 e)*eval w.1 (B e.1 e.2):=by
  simp [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,readMatrix,Fintype.sum_prod_type,Matrix.conjTranspose_apply]
  exact sum_comm
 unfold jointPolyDensity
 rw [E,F]
 simp_rw [Finset.mul_sum,Finset.sum_mul]
 rw [sum_comm]
 apply sum_congr rfl;intro e he
 apply sum_congr rfl;intro f hf
 unfold jointTerm xComponent;rw [map_mul];ring

theorem joint_poly_L1(L:MvPolynomial (ZLabel N) ℂ)(A B:PM N):
 Integrable (jointPolyDensity L A B) (jointLaw N):=by
 have E:jointPolyDensity L A B=(fun w:Joint N=>∑e:Edge N,∑f:Edge N,jointTerm L A B e f w.1*xComponent e f w.2):=funext (joint_poly_expand L A B)
 rw [E]
 apply integrable_finsetSum;intro e he
 apply integrable_finsetSum;intro f hf
 have U:Integrable (jointTerm L A B e f) (Gaussian.ensemble (ZLabel N)):=Gaussian.integrable_pair _ _
 have V:Integrable (xComponent e f) (Gaussian.ensemble (Edge N)):=by
  unfold xComponent
  simpa only [eval_X] using (Gaussian.integrable_pair (X f:P N) (X e:P N))
 exact U.mul_prod V

theorem measured_joint_poly(L:MvPolynomial (ZLabel N) ℂ)(A B:PM N):
 (∫w,jointPolyDensity L A B w ∂jointLaw N)=Gaussian.inner L (Matrix.trace (A*B)):=by
 unfold jointLaw
 rw [integral_prod _ (joint_poly_L1 L A B)]
 unfold Gaussian.inner
 apply integral_congr_ae
 filter_upwards [] with z
 have E(x:Edge N→ℂ):jointPolyDensity L A B (z,x)=conj (eval z L)*
  (Matrix.trace (readMatrix N x*(eval z).mapMatrix A)*Matrix.trace ((readMatrix N x)ᴴ*(eval z).mapMatrix B)):=by
   unfold jointPolyDensity;ring
 simp_rw [E]
 rw [integral_const_mul,actual_bridge]
 congr 1
 rw [AddMonoidHom.map_trace]
 exact congrArg Matrix.trace (map_mul (eval z).mapMatrix A B).symm

#print axioms joint_poly_L1
#print axioms measured_joint_poly
end AdS5CFT4.Protected.OneBridge

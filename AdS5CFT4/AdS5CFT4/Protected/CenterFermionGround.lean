import AdS5CFT4.Protected.CenterTraceLetters
import AdS5CFT4.Protected.HermitianWickDictionary
import Mathlib.Algebra.Polynomial.Derivative
/-! # Which fermions correspond to SU(N)? Exactly the unexcited center oscillator
The rows of a single U(N) Young basis are not independently orthogonal at
zero trace. A simultaneous translation fixes the Vandermonde; killing the
center lowering operator is equivalent to projecting the symmetric factor.
The matrix/oscillator Gram has the original measured normalization. -/
noncomputable section
namespace AdS5CFT4.Protected.WickReal.Center
open MvPolynomial Matrix Finset MeasureTheory
open AdS5CFT4.Moduli.LLM.Radial
open AdS4CFT3.D4FluxActualSchurQuotient (sea sea_ne)
open AdS4CFT3.D4FluxActualEigenvalueDiagonalFactors (P)
open scoped ComplexConjugate Classical
variable {N:ℕ}
def wave(N:ℕ)(p:Letters):P N:=sea N*Traceless.projectDiag N (E N p)
lemma oscillator (p:Letters):T N (shifted N p)=wave N p:=by rw [T,wave,all_cartan]
theorem measured_ground (p q:Letters):
 (∫u,conj (Herm.insertion (Traceless.project N (M N p)) u)*Herm.insertion (Traceless.project N (M N q)) u
 ∂realEnsemble (Herm.Edge N))*Gaussian.inner (sea N) (sea N)=Gaussian.inner (wave N p) (wave N q):=by
 rw [Herm.traceless_hermitian,all_matrix,all_matrix,AdS5CFT4.Moduli.LLM.Radial.measured_isometry,oscillator,oscillator]
lemma lower_x(i:Fin N):v 0 (X i:P N)=1:=by simp [v,pderiv_X,Pi.single_apply]
lemma lower_total(N:ℕ):v 0 (Traceless.total N)=(N:P N):=by
 classical
 simp [v,Traceless.total,map_sum,pderiv_X,Pi.single_apply]
lemma lower_sub(f g:P N):v 0 (f-g)=v 0 f-v 0 g:=by simp [v,sum_sub_distrib]
lemma lower_projection(hN:0<N)(f:P N):v 0 (Traceless.projectDiag N f)=0:=by
 have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 induction f using MvPolynomial.induction_on with
 | C c=>simp [Traceless.projectDiag,v_constant]
 | add a b ha hb=>simp [v_add,ha,hb]
 | mul_X a i ha=>
   rw [map_mul,v_product,ha,zero_mul,zero_add]
   have d:v 0 (Traceless.projectDiag N (X i))=0:=by
     rw [Traceless.projectDiag,aeval_X,lower_sub,lower_x,v_product,v_constant,lower_total,zero_mul,zero_add]
     rw [←show C (N:ℂ)=(N:P N) by simp,←map_mul,inv_mul_cancel₀ hn,map_one,sub_self]
   rw [d,mul_zero]
def slide (z:Fin N→ℂ):P N→ₐ[ℂ]Polynomial ℂ:=aeval (fun i=>Polynomial.C (z i)+Polynomial.X)
lemma slide_value (f:P N)(z:Fin N→ℂ)(a:ℂ):Polynomial.eval a (slide z f)=eval (fun i=>z i+a) f:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp [slide]
 | add f g hf hg=>simp [hf,hg]
 | mul_X f i hf=>rw [map_mul,Polynomial.eval_mul,map_mul,hf];simp [slide]
lemma slide_deriv(f:P N)(z:Fin N→ℂ):Polynomial.derivative (slide z f)=slide z (v 0 f):=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp [slide,v_constant]
 | add f g hf hg=>simp [v_add,hf,hg]
 | mul_X f i hf=>
   rw [map_mul,Polynomial.derivative_mul,hf,v_product,map_add,map_mul,map_mul,lower_x,map_one,mul_one]
   simp [slide]
lemma translation (f:P N)(h:v 0 f=0)(z:Fin N→ℂ)(a:ℂ):eval (fun i=>z i+a) f=eval z f:=by
 have d:Polynomial.derivative (slide z f)=0:=by rw [slide_deriv,h,map_zero]
 have c:=Polynomial.eq_C_of_derivative_eq_zero d
 have q:Polynomial.eval a (slide z f)=Polynomial.eval 0 (slide z f):=by rw [c];simp
 simpa [slide_value] using q
theorem ground_iff {hN:0<N}(f:P N):
 v 0 (sea N*f)=0 ↔ Traceless.projectDiag N f=f:=by
 rw [v_product,sea_center,zero_mul,zero_add,mul_eq_zero,or_iff_right (sea_ne N)]
 constructor
 · intro h;apply MvPolynomial.funext;intro z
   rw [Traceless.eval_projectDiag]
   change eval (fun i=>z i-(∑j,z j)/N) f=_
   simpa [sub_eq_add_neg] using translation f h z (-((∑j,z j)/N))
 · intro h;rw [←h];exact lower_projection hN _
theorem ground_state (hN:0<N)(p:Letters):v 0 (wave N p)=0:=by
 rw [wave,v_product,sea_center,lower_projection hN,zero_mul,mul_zero,add_zero]
end AdS5CFT4.Protected.WickReal.Center
#print axioms AdS5CFT4.Protected.WickReal.Center.measured_ground
#print axioms AdS5CFT4.Protected.WickReal.Center.ground_iff

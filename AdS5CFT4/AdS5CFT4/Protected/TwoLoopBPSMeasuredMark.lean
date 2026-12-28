import AdS5CFT4.Protected.TwoLoopBPSLiteralGradientNormalization
noncomputable section
namespace AdS5CFT4.Protected.TwoLoopBPS
open Matrix Finset MvPolynomial MeasureTheory
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate
variable {K N:ℕ}
lemma inner_nsmul_actual_right(m:ℕ)(F G:Poly K N):Gaussian.inner F (m•G)=(m:ℂ)*Gaussian.inner F G:=by
 induction m with
 |zero=>simp [Gaussian.inner_coeff]
 |succ m ih=>rw [succ_nsmul,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,ih,Nat.cast_succ];ring
lemma inner_const_mul_actual_right(c:ℂ)(F G:Poly K N):Gaussian.inner F (C c*G)=c*Gaussian.inner F G:=by
 unfold Gaussian.inner;rw [←integral_const_mul];congr 1;funext z;simp;ring
lemma literal_inner_adj_reverse(e:Coord K N)(F G:Poly K N):Gaussian.inner F (X e*G)=Gaussian.inner (pderiv e F) G:=by
 rw [←inner_conj,actual_adjoint,inner_conj]
theorem actual_mark_product_pair(hN:2≤N)(a:Fin K)(q:ℕ)(i j u v:Fin N):
 Gaussian.inner (pureTrace N a (q+1)) (X (a,i,j)*firstMark a (u,v) q)=
 (Gaussian.inner (pureTrace N a (q+1)) (pureTrace N a (q+1))/((N:ℂ)^2-1))*literalColorProj i j u v:=by
 have W:=actual_pure_trace_covariance hN a q i j u v
 unfold literalGrad at W
 rw [actual_pure_trace_first a (u,v) q,inner_nsmul_actual_right] at W
 rw [literal_inner_adj_reverse]
 apply mul_left_cancel₀ (show ((q+1:ℕ):ℂ)≠0 by exact_mod_cast (show q+1≠0 by omega))
 rw [W];ring
#print axioms actual_mark_product_pair
end AdS5CFT4.Protected.TwoLoopBPS

import AdS5CFT4.Protected.FiniteColorScalarBargmannGram
import AdS5CFT4.Protected.FiniteColorFtermLiteralLog
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity gram gram_smul_left)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (graphLog actual_integrated_log)
open AdS5CFT4.Protected.Witten (E)
open MvPolynomial
open scoped Classical ComplexConjugate
variable {K N m:ℕ}{a:Fin (m+2)→Label K 0}
lemma actual_scalar_span_bargmann_gram(x y:ScalarPhysicalSpan N a):
 Gaussian.inner (scalarBargmannRead K N x.val) (scalarBargmannRead K N y.val)=gram x.val y.val:=by
 obtain ⟨v,V⟩:=x.property;obtain ⟨w,W⟩:=y.property
 change scalarFockPacket N a v=x.val at V
 change scalarFockPacket N a w=y.val at W
 rw [←V,←W];exact actual_scalar_bargmann_gram a v w
theorem actual_scalar_source_marginal_log(hN:0<N)(x:ScalarPhysicalSpan N a){u v:E 4}(sep:v≠u)(g L:ℝ)(hL:0≤L):
 graphLog (scalarBargmannRead K N x.val) (scalarBargmannRead K N x.val) u v g L=
 -2*(g^2*(N:ℝ)/(16*Real.pi^2))*L*(gram (H (scalarPairDensity K) x.val) x.val).re:=by
 rw [actual_integrated_log _ _ sep g L hL,actual_Hhol_read hN,MvPolynomial.smul_eq_C_mul,inner_scalarL]
 let y:ScalarPhysicalSpan N a:=⟨H (scalarPairDensity K) x.val,actual_scalar_span_invariant hN a x.val x.property⟩
 have G:Gaussian.inner (scalarBargmannRead K N (H (scalarPairDensity K) x.val)) (scalarBargmannRead K N x.val)=gram (H (scalarPairDensity K) x.val) x.val:=actual_scalar_span_bargmann_gram y x
 rw [G]
 have C0:((N:ℂ)/2)=((((N:ℝ)/2):ℝ):ℂ):=by push_cast <;> rfl
 rw [C0,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
 field_simp [Real.pi_ne_zero] <;> ring
theorem actual_scalar_eigen_marginal_log(hN:0<N)(x:ScalarPhysicalSpan N a)(e:ℝ)(N0:gram x.val x.val=1)(H0:H (scalarPairDensity K) x.val=(e:ℂ)•x.val){u v:E 4}(sep:v≠u)(g L:ℝ)(hL:0≤L):
 graphLog (scalarBargmannRead K N x.val) (scalarBargmannRead K N x.val) u v g L=
 -2*(g^2*(N:ℝ)/(16*Real.pi^2))*e*L:=by
 rw [actual_scalar_source_marginal_log hN x sep g L hL,H0,gram_smul_left,N0,Complex.star_def,Complex.conj_ofReal,mul_one,Complex.ofReal_re]
 ring
#print axioms actual_scalar_span_bargmann_gram
#print axioms actual_scalar_source_marginal_log
#print axioms actual_scalar_eigen_marginal_log
end AdS5CFT4.Protected.MultiFlavorJM

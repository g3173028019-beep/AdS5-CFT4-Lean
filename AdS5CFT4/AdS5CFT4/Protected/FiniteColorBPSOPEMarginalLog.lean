import AdS5CFT4.Protected.FiniteColorScalarMarginalLog
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset
open AdS5CFT4.SUSY.FullMixed (Label H scalarPairDensity gram gram_sum_left gram_smul_left)
open AdS5CFT4.Protected.FiniteColorFtermLiteral (graphLog)
open AdS5CFT4.Protected.Witten (E)
open scoped Classical ComplexConjugate BigOperators
variable {K N m:ℕ}{a:Fin (m+2)→Label K 0}
theorem actual_scalar_source_first_moment(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)
 (e:ScalarSpecIndex N a→ℝ)(H0:∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)(x:ScalarPhysicalSpan N a):
 (gram (H (scalarPairDensity K) x.val) x.val).re=∑i:ScalarSpecIndex N a,e i*‖scalarSourceOverlap B x i‖^2:=by
 have R:=actual_scalar_residual_reconstruct B e H0 x 0
 simp only [Complex.ofReal_zero,zero_smul,sub_zero] at R
 rw [R,scalarBasisPacket,gram_sum_left,Complex.re_sum]
 apply sum_congr rfl;intro i _
 rw [gram_smul_left]
 change (star ((e i:ℂ)*B.repr x i)*scalarSourceOverlap B x i).re=_
 have T:star ((e i:ℂ)*B.repr x i)*scalarSourceOverlap B x i=((e i*‖scalarSourceOverlap B x i‖^2:ℝ):ℂ):=by
   rw [←scalar_source_overlap_repr B O x i,Complex.star_def,map_mul,Complex.conj_ofReal,Complex.ofReal_mul,Complex.ofReal_pow,←Complex.mul_conj']
   ring
 rw [T,Complex.ofReal_re]
lemma actual_scalar_source_normalized_mean(B:ScalarSpecBasis N a)(O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)
 (e:ScalarSpecIndex N a→ℝ)(H0:∀i,H (scalarPairDensity K) (B i).val=(e i:ℂ)•(B i).val)(x:ScalarPhysicalSpan N a):
 (gram (H (scalarPairDensity K) x.val) x.val).re/(gram x.val x.val).re=∑i:ScalarSpecIndex N a,e i*scalarSourceWeight B x i:=by
 rw [actual_scalar_source_first_moment B O e H0 x]
 unfold scalarSourceWeight
 simp_rw [←mul_div_assoc]
 rw [←sum_div]
variable {p q:ℕ}
theorem actual_bps_OPE_marginal_log(hN:0<N)(s:P (p+1))(t:P (q+1))(B:ScalarSpecBasis N (bpsBlockLabel p q))
 (O:∀i j,gram (B i).val (B j).val=if i=j then 1 else 0)(e:ScalarSpecIndex N (bpsBlockLabel p q)→ℝ)
 (H0:∀i,H (scalarPairDensity 2) (B i).val=(e i:ℂ)•(B i).val){u v:E 4}(sep:v≠u)(g L:ℝ)(hL:0≤L):
 graphLog (scalarBargmannRead 2 N (bpsFixedSource N s t).val) (scalarBargmannRead 2 N (bpsFixedSource N s t).val) u v g L/(bpsExternalNorm N s*bpsExternalNorm N t)=
 -2*(g^2*(N:ℝ)/(16*Real.pi^2))*L*(∑i:ScalarSpecIndex N (bpsBlockLabel p q),e i*‖bpsOPEAmplitude B s t i‖^2):=by
 let x:=bpsFixedSource N s t
 have M:(gram (H (scalarPairDensity 2) x.val) x.val).re/(bpsExternalNorm N s*bpsExternalNorm N t)=∑i:ScalarSpecIndex N (bpsBlockLabel p q),e i*scalarSourceWeight B x i:=by
   rw [←actual_bps_fixed_source_norm N s t]
   exact actual_scalar_source_normalized_mean B O e H0 x
 change graphLog (scalarBargmannRead 2 N x.val) (scalarBargmannRead 2 N x.val) u v g L/(bpsExternalNorm N s*bpsExternalNorm N t)=_
 rw [actual_scalar_source_marginal_log hN x sep g L hL]
 calc _= -2*(g^2*(N:ℝ)/(16*Real.pi^2))*L*((gram (H (scalarPairDensity 2) x.val) x.val).re/(bpsExternalNorm N s*bpsExternalNorm N t)):=by ring
      _=_:=by rw [M];simp_rw [actual_bps_OPE_weight hN] <;> rfl
#print axioms actual_scalar_source_first_moment
#print axioms actual_scalar_source_normalized_mean
#print axioms actual_bps_OPE_marginal_log
end AdS5CFT4.Protected.MultiFlavorJM

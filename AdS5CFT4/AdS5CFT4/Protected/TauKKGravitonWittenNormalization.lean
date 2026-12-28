import AdS5CFT4.Protected.TauKKGravitonWittenIntegral
import AdS5CFT4.Protected.KKSourceLegs
import AdS5CFT4.Protected.TensorSourceBoundary
/-! Canonical nonzero-harmonic scalar and actual spin-two Dirichlet
source normalization in the selected stripped symmetric-traceless
tensor convention. The scalar dimensions are k+4,l+4 (not k,l),
the TT dimension is k+l+4 from its own original KK equation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
open Real MeasureTheory Witten Witten.Contact
open AdS5CFT4.Protected.KK.ThreeForm.TauGraviton
open AdS5CFT4.Protected.ChiralKK

def sourceProduct(k l:ℕ):ℝ:=
 ChiralKK.source (k+4)*ChiralKK.source (l+4)*TensorSource.normC (k+l+4)
def normProduct(k l:ℕ):ℝ:=
 ChiralKK.response (k+4)*ChiralKK.response (l+4)*TensorSource.response (k+l)

def canonicalDensity(P:ℝ)(k l:ℕ)(a b:E4)(i j:Fin 4)(Z:Point 4):ℝ:=
 cubicCoupling P k l*sourceProduct k l*physicalDensity k l a b i j Z

theorem actual_separated_vertex(P:ℝ)(k l:ℕ){a b:E4}(ab:a≠b){i j:Fin 4}(ij:i≠j):
 Integrable (canonicalDensity P k l a b i j) (halfSpace 4)∧
 (∫Z,canonicalDensity P k l a b i j Z ∂(halfSpace 4))=
 -(cubicCoupling P k l*sourceProduct k l*rawCoeff k l)*(b i-a i)*(b j-a j)/dist a b^6:=by
 obtain ⟨L,E⟩:=actual_absolute_three k l ab ij
 refine ⟨L.const_mul _,?_⟩
 simp only [canonicalDensity,integral_const_mul,E];ring

def normOPEsq(P:ℝ)(k l:ℕ):ℝ:=
 (cubicCoupling P k l*sourceProduct k l*rawCoeff k l)^2/normProduct k l

lemma source_scalar_read(k:ℕ):ChiralKK.source (k+4)=((k:ℝ)+3)*(k+2)/π^2:=by
 rw [ChiralKK.source,if_neg (by omega)]
 unfold boundaryC
 push_cast
 ring
lemma norm_scalar_read(k:ℕ):ChiralKK.response (k+4)=2*((k:ℝ)+3)*(k+2)^2/π^2:=by
 rw [ChiralKK.response,if_neg (by omega)]
 unfold boundaryC
 push_cast
 ring

lemma source_ratio(k l:ℕ):
 (sourceProduct k l*rawCoeff k l)^2/normProduct k l=
 2/(π^2*((k:ℝ)+3)*(l+3)*(k+l+5)):=by
 unfold sourceProduct normProduct rawCoeff
 rw [source_scalar_read,source_scalar_read,norm_scalar_read,norm_scalar_read,TensorSource.response]
 unfold TensorSource.normC
 push_cast
 field_simp [Real.pi_ne_zero,show (k:ℝ)+2≠0 by positivity,show (k:ℝ)+3≠0 by positivity,
   show (l:ℝ)+2≠0 by positivity,show (l:ℝ)+3≠0 by positivity,
   show (k:ℝ)+l+2≠0 by positivity,show (k:ℝ)+l+5≠0 by positivity]
 ring

theorem unit_selected_OPE{P:ℝ}{N:ℕ}(hN:0<N)(Pval:P=(N:ℝ)^2/(8*π^5))(k l:ℕ):
 normOPEsq P k l=16*degRatio k l/
 ((N:ℝ)^2*((k:ℝ)+3)*(l+3)*(k+l+5)):=by
 have hP:0<P:=by rw [Pval];positivity
 unfold normOPEsq
 rw [mul_assoc,mul_pow,mul_div_assoc,source_ratio,absolute_vertex_sq hP,Pval]
 field_simp [Real.pi_ne_zero,show (N:ℝ)≠0 by exact_mod_cast hN.ne',
   show (k:ℝ)+3≠0 by positivity,show (l:ℝ)+3≠0 by positivity,show (k:ℝ)+l+5≠0 by positivity]
 ring

#print axioms actual_separated_vertex
#print axioms unit_selected_OPE
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead

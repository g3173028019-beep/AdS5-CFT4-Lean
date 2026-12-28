import AdS5CFT4.Protected.MixedKKVectorContact
import AdS5CFT4.Protected.MixedKKCanonicalVector
import AdS5CFT4.Protected.ProcaSourceBoundary
import AdS5CFT4.Protected.ProcaSourceInfinity
/-! Absolute selected polarization, normalized with the original
quadratic scalar/Proca actions and measured boundary two-point
fluxes. The result is the magnitude-squared of one genuine
(2,p,p+1) cubic coefficient, not a complete R-symmetry tensor
or all-channel four-point amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.VectorVertex
open Real MeasureTheory Witten Witten.Contact ChiralKK
def rawCurrentCoeff(n:ℕ):ℝ:=2*π^2/(((n:ℝ)+2)*((n:ℝ)+3))
def threeSource(n:ℕ):ℝ:=ChiralKK.source 2*ChiralKK.source (n+2)*Witten.ProcaSource.normC (n+3)
def measuredThree(n:ℕ)(a b:E4)(i:Fin 4)(Z:Point 4):ℝ:=
 threeSource n*currentDensity ((n:ℝ)+2) a b i Z
theorem original_three(n:ℕ){a b:E4}(ab:a≠b)(i:Fin 4):
 Integrable (measuredThree n a b i) (halfSpace 4) ∧
 (∫ Z,measuredThree n a b i Z ∂halfSpace 4)=threeSource n*rawCurrentCoeff n*(b i-a i)/dist a b^2:=by
 have hp:2≤(n:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
 obtain ⟨L,H⟩:=real_current hp ab i
 refine ⟨L.const_mul _,?_⟩
 simp only [measuredThree,integral_const_mul,H,rawCurrentCoeff]
 ring
def twoProduct(n:ℕ):ℝ:=ChiralKK.response 2*ChiralKK.response (n+2)*Witten.ProcaSource.response n
def OPEsq(N n:ℕ):ℝ:=canonicalSq N n*(threeSource n*rawCurrentCoeff n)^2/twoProduct n
theorem selected_coefficient(N n:ℕ)(hn:0<N):
 OPEsq N n=((n:ℝ)+1)/(((n:ℝ)+3)*(N:ℝ)^2):=by
 have hp:2≤n+2:=by omega
 have a:0<(n:ℝ)+1:=by positivity
 have b:0<(n:ℝ)+2:=by positivity
 have c:0<(n:ℝ)+3:=by positivity
 have A:=ChiralKK.positive_source (k:=2) (by omega)
 have B:=ChiralKK.positive_source hp
 have H:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 unfold OPEsq twoProduct threeSource rawCurrentCoeff Witten.ProcaSource.response Witten.ProcaSource.normC
 rw [canonical N n hn,ChiralKK.leg_response (k:=2) (by omega),ChiralKK.leg_response hp]
 push_cast
 norm_num
 field_simp [pi_ne_zero,H,a.ne',b.ne',c.ne',A.ne',B.ne'] <;>ring
/-- For p=2 the spin-one field is precisely the massless R-current
source normalization. Its selected light polarization gives 1/(3N²). -/
theorem current_component(N:ℕ)(h:0<N):OPEsq N 0=1/(3*(N:ℝ)^2):=by
 rw [selected_coefficient N 0 h];norm_num
end AdS5CFT4.Protected.MixedExchange.VectorVertex
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.original_three
#print axioms AdS5CFT4.Protected.MixedExchange.VectorVertex.selected_coefficient

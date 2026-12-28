import AdS5CFT4.Protected.MixedKKSpinTwoContact
import AdS5CFT4.Protected.MixedKKSpinTwoAngular
import AdS5CFT4.Protected.TensorSourceBoundary
/-! Selected spin-two mixed-channel coefficient with the symmetric
traceless spatial tensor stripped. The Witten integral is the
explicit spatial-slice prescription of MixedKKSpinTwoContact.
Regulator independence of the *unprojected* critical joint integral
and a full all-channel 22pp tensor decomposition are not claimed. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.SpinTwo
open Real Witten ChiralKK MeasureTheory Witten.Contact
def twoProduct(n:ℕ):ℝ:=ChiralKK.response 2*ChiralKK.response (n+2)*
 Witten.TensorSource.response n
def threeSource(n:ℕ):ℝ:=ChiralKK.source 2*ChiralKK.source (n+2)*Witten.TensorSource.normC (n+4)
def sourceDepth(n:ℕ)(a b:E4)(i j:Fin 4)(z:ℝ):ℝ:=threeSource n*depth n a b i j z
theorem original_three(n:ℕ){a b:E4}(ab:a≠b){i j:Fin 4}(ij:i≠j):
 Integrable (sourceDepth n a b i j) rayMeasure ∧
 (∫ z,sourceDepth n a b i j z ∂rayMeasure)=
 -(threeSource n*rawSpinCoeff n)*(b i-a i)*(b j-a j)/dist a b^2:=by
 obtain ⟨L,H⟩:=actual_iterated n ab ij
 refine ⟨L.const_mul _,?_⟩
 simp only [sourceDepth,integral_const_mul,H];ring
def OPEsq(N n:ℕ):ℝ:=canonicalSq N n*(threeSource n*rawSpinCoeff n)^2/twoProduct n
theorem selected_coefficient(N n:ℕ)(hn:0<N):
 OPEsq N n=32*((n:ℝ)+2)^2*((n:ℝ)+1)/
 (((n:ℝ)+3)^2*((n:ℝ)+4)^2*((n:ℝ)+5)*(N:ℝ)^2):=by
 have hp:2≤n+2:=by omega
 have a:0<(n:ℝ)+1:=by positivity
 have b:0<(n:ℝ)+2:=by positivity
 have c:0<(n:ℝ)+3:=by positivity
 have d:0<(n:ℝ)+4:=by positivity
 have e:0<(n:ℝ)+5:=by positivity
 have A:=ChiralKK.positive_source (k:=2) (by omega)
 have B:=ChiralKK.positive_source hp
 have H:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 unfold OPEsq twoProduct threeSource rawSpinCoeff TensorSource.response TensorSource.normC
 rw [canonical N n hn,ChiralKK.leg_response (k:=2) (by omega),ChiralKK.leg_response hp]
 push_cast
 norm_num
 field_simp [pi_ne_zero,H,a.ne',b.ne',c.ne',d.ne',e.ne',A.ne',B.ne'] <;>ring
/-- At p=2, the stripped coefficient is the independent normalized
stress Ward value squared, (4/(3√10 N))² = 8/(45N²). -/
theorem stress_read(N:ℕ)(h:0<N):OPEsq N 0=8/(45*(N:ℝ)^2):=by
 rw [selected_coefficient N 0 h];norm_num;ring
end AdS5CFT4.Protected.MixedExchange.SpinTwo
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.selected_coefficient

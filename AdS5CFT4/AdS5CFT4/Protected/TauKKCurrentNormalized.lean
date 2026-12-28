import AdS5CFT4.Protected.TauKKCurrentDensity
/-! Canonical absolute scalar-current-scalar separated coefficient,
for the selected scalar harmonic of dimension k+4. Source Δ mass
from the absolutely convergent actual kernel integral; C_J scalar
normalization follows the independent historical Maxwell Dirichlet
source/response, and the physical SO(2) unit source follows original
KKVectorSourceUnit (no fitting to the 3-point Ward identity).
Complex phase fixed by the original charged current orientation. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.TauCurrent
open Real MeasureTheory Witten Witten.Contact

def scalarSource(p:ℝ):ℝ:=(kernelMass 4 p)⁻¹
def scalarResponse(p:ℝ):ℝ:=(2*p-4)*scalarSource p
def vectorSource:ℝ:=3/π^2

lemma source_read{p:ℝ}(h:2<p):scalarSource p=(p-1)*(p-2)/π^2:=by
 unfold scalarSource;rw [mass_four h,inv_div]
lemma positive_response{p:ℝ}(h:2<p):0<scalarResponse p:=by
 unfold scalarResponse
 rw [source_read h]
 exact mul_pos (by linarith) (div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos pi_pos))

/-- Source-normalized with a unit geometrical SO(2) source, not yet
a unit-normalized R-current operator. A canonical complex scalar
kinetic density has the single oriented vertex k (the overall i
and charge orientation are suppressed in this real coefficient). -/
def normalizedDensity(p:ℝ)(k:ℕ)(a b:E 4)(i:Fin 4)(Z:Point 4):ℝ:=
 (k:ℝ)*(scalarSource p)^2*vectorSource*physicalDensity p a b i Z

theorem exact_linking_coefficient{p:ℝ}(h:2<p):
 (scalarSource p)^2*vectorSource*(π^2/(3*(p-1)))=scalarResponse p/(2*π^2):=by
 rw [scalarResponse,source_read h]
 unfold vectorSource
 field_simp [pi_ne_zero,show p-1≠0 by linarith] <;>ring

theorem actual_normalized_three(k:ℕ){p:ℝ}(h:2<p){a b:E 4}(ab:a≠b)(i:Fin 4):
 Integrable (normalizedDensity p k a b i) (halfSpace 4) ∧
 (∫Z,normalizedDensity p k a b i Z ∂halfSpace 4)=
 (k:ℝ)*scalarResponse p/(2*π^2)*(b i-a i)*(dist a b)^(-2*(p-1)):=by
 obtain ⟨I,E⟩:=original_current h ab i
 unfold normalizedDensity
 refine ⟨I.const_mul _,?_⟩
 rw [integral_const_mul,E]
 have H:=exact_linking_coefficient h
 linear_combination (norm:=ring_nf) (k:ℝ)*(b i-a i)*(dist a b)^(-2*(p-1))*H

def RcurrentResponse(N:ℕ):ℝ:=3*(N:ℝ)^2/(4*π^4)
def OPEsq(p:ℝ)(k N:ℕ):ℝ:=
 ((k:ℝ)*scalarResponse p/(2*π^2))^2/
 ((scalarResponse p)^2*RcurrentResponse N)

theorem unit_OPE{k N:ℕ}(hN:0<N):
 OPEsq ((k:ℝ)+4) k N=(k:ℝ)^2/(3*(N:ℝ)^2):=by
 have R:scalarResponse ((k:ℝ)+4)≠0:=(positive_response (by linarith [Nat.cast_nonneg (α:=ℝ) k])).ne'
 have M:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 unfold OPEsq RcurrentResponse
 field_simp [R,M,pi_ne_zero] <;>ring

#print axioms actual_normalized_three
#print axioms unit_OPE
end AdS5CFT4.Protected.KK.TauCurrent

import AdS5CFT4.Protected.MixedTensorFourContact
import AdS5CFT4.Protected.MixedKKSpinTwoAngular
import AdS5CFT4.Protected.MixedProcaNormalizedFour
/-! Normalization of the one physical mixed massive-tensor channel.
The independent quadratic/cubic reduced-action convention here is
AF hep-th/9912210v4 (2.17),(2.23). The unit source in the newly
proved FP inverse is trace-reversed Einstein with leading -□/2.
The canonically normalized tensor therefore obeys 2 E_FP(h)=g T/2
(trace reversed), since the two distinct scalar derivative terms
combine into g h^{ij}T_ij/2. Consequently the two vertices contribute
g²/8 times the unit-source full tensor contraction, before external
scalar two-point normalization. No matching coefficient is fitted. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Graviton.MixedTensor
open Real MeasureTheory Contact Four
open VectorExchange.Mixed
open MixedExchange.SpinTwo
def tensorPhysicalFactor(N n:ℕ):ℝ:=MixedExchange.SpinTwo.canonicalSq N n/8*externalFactor n
theorem physical_tensor_factor(N n:ℕ)(hN:0<N):tensorPhysicalFactor N n=
 ((n:ℝ)+1)/(2*π^2*(N:ℝ)^2):=by
 have hp:2≤n+2:=by omega
 have A:=ChiralKK.positive_source (k:=2) (by omega)
 have B:=ChiralKK.positive_source hp
 have a:0<(n:ℝ)+1:=by positivity
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 unfold tensorPhysicalFactor externalFactor
 rw [MixedExchange.SpinTwo.canonical N n hN,ChiralKK.leg_response (k:=2) (by omega),ChiralKK.leg_response hp]
 push_cast;norm_num
 field_simp [H,pi_ne_zero,A.ne',B.ne',a.ne'] <;>ring
def physicalTensorDiagram(N n:ℕ)(a b c e:E4):ℝ:=tensorPhysicalFactor N n*tensorDiagram n a b c e
theorem physical_tensor_contact(N n:ℕ)(hN:0<N){a b c e:E4}(h:separated a b c e):
 physicalTensorDiagram N n a b c e=
 -16*((n:ℝ)+1)*((n:ℝ)+2)^2/(π^2*(N:ℝ)^2*((n:ℝ)+3)*((n:ℝ)+4)*dist a b^2)*
 ((∫ X,doubleMark n a b c e b c b e X ∂halfSpace 4)-
  (∫ X,doubleMark n a b c e b c a e X ∂halfSpace 4)-
  (∫ X,doubleMark n a b c e a c b e X ∂halfSpace 4)+
  (∫ X,doubleMark n a b c e a c a e X ∂halfSpace 4)+
  (∫ X,doubleMark n a b c e a b c e X ∂halfSpace 4)):=by
 rw [physicalTensorDiagram,physical_tensor_factor N n hN,(integrated_tensor n h).2]
 unfold factor pval
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have A:((n:ℝ)+3)≠0:=by positivity
 have B:((n:ℝ)+4)≠0:=by positivity
 field_simp [H,A,B,pi_ne_zero,(dist_pos.mpr h.1).ne'] <;>ring
/-- At p=2, with L³/G₅=2N²/π, the factor is exactly the known
Einstein source normalization (1/2)(8πG₅/L³) normC_BF². -/
theorem stress_factor(N:ℕ)(hN:0<N):tensorPhysicalFactor N 0=1/(2*π^2*(N:ℝ)^2):=by rw [physical_tensor_factor N 0 hN];norm_num
end AdS5CFT4.Protected.Witten.Graviton.MixedTensor
#print axioms AdS5CFT4.Protected.Witten.Graviton.MixedTensor.physical_tensor_contact

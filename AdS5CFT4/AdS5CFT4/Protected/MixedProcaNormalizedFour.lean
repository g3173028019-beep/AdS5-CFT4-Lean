import AdS5CFT4.Protected.MixedProcaFourContact
import AdS5CFT4.Protected.MixedKKCanonicalVector
/-! Physical normalization of the one selected mixed angular channel.
The independently normalized canonical cubic coupling and each
actual scalar boundary two-point norm are kept separate from the
new local five-dimensional inverse. No fitted Mellin residue or
choice of bulk coupling from the CFT coefficient is used. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Mixed
open Real ChiralKK MixedExchange.VectorVertex MeasureTheory Contact Four
def externalFactor(n:ℕ):ℝ:=(ChiralKK.source 2)^2*(ChiralKK.source (n+2))^2/
 (ChiralKK.response 2*ChiralKK.response (n+2))
def physicalFactor(N n:ℕ):ℝ:=canonicalSq N n*externalFactor n
theorem physical_factor(N n:ℕ)(h:0<N):physicalFactor N n=
 ((n:ℝ)+1)*((n:ℝ)+2)^2/(2*π^2*(N:ℝ)^2):=by
 have hp:2≤n+2:=by omega
 have A:=ChiralKK.positive_source (k:=2) (by omega)
 have B:=ChiralKK.positive_source hp
 have a:0<(n:ℝ)+1:=by positivity
 have H:(N:ℝ)≠0:=by exact_mod_cast h.ne'
 unfold physicalFactor externalFactor
 rw [canonical N n h,ChiralKK.leg_response (k:=2) (by omega),ChiralKK.leg_response hp]
 push_cast;norm_num
 field_simp [H,pi_ne_zero,A.ne',B.ne',a.ne'] <;>ring
-- Two insertions of the same selected angular current; the signs in
-- the antisymmetric bilinear agree after sewing the two vertices.
def physicalDiagram(N n:ℕ)(a b c e:E4):ℝ:=physicalFactor N n*exchange n a b c e
theorem normalized_contact(N n:ℕ)(hN:0<N){a b c e:E4}(h:separated a b c e):
 physicalDiagram N n a b c e=
 ((n:ℝ)+1)*((n:ℝ)+2)/(2*π^2*(N:ℝ)^2*dist a b^2)*
 (-2*(∫ X,mark n a b c e a c X ∂halfSpace 4)+
  ((n:ℝ)+2)*(∫ X,mark n a b c e a e X ∂halfSpace 4)+
  2*(∫ X,mark n a b c e b c X ∂halfSpace 4)-((n:ℝ)+2)*(∫ X,mark n a b c e b e X ∂halfSpace 4)):=by
 rw [physicalDiagram,physical_factor N n hN,(complete_contact n h).2]
 have H:(N:ℝ)≠0:=by exact_mod_cast hN.ne'
 have B:((n:ℝ)+2)≠0:=by positivity
 field_simp [H,B,pi_ne_zero,(dist_pos.mpr h.1).ne'] <;>ring
end AdS5CFT4.Protected.Witten.VectorExchange.Mixed
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.Mixed.normalized_contact

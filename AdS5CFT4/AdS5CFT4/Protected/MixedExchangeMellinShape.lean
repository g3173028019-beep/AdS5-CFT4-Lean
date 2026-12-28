import AdS5CFT4.Protected.ConformalShape
import AdS5CFT4.Protected.MellinRealTransform

/-! Mixed projective shape (weights (2,1,p,p−1)) and the additional
shifted-pair factor 1/U. Same positive two-cross-ratio coordinates
and actual three shape variables as the unshifted diagram. The
connection to the original Witten integral is independently checked
in MixedExchangeProjective, not assumed here. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.MixedExchange
open Real MeasureTheory AdS5CFT4.Protected.Witten.Contact.Four

def shapeMixed(p U V:ℝ)(u:Shape):ℝ:=u.2.1^(p-1)*u.2.2^(p-2)*(Mellin.Q U V u.2.2 u.1 u.2.1)^(-(p+1))
def mixedProfile(p U V:ℝ):ℝ:=(∫u,shapeMixed p U V u ∂triples)/U
end AdS5CFT4.Protected.Witten.MixedExchange

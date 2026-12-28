import AdS5CFT4.Gauge.TTTWeylVacuum
import AdS5CFT4.Gauge.TTTQuarticGeneric
/-! Finite original IIB quartic contractions preserve entrywise
limits. This is the genuine local curvature density Peano coefficient,
not an imposed vanishing Taylor series or a full boundary correlator. -/
noncomputable section
namespace AdS5CFT4.Gauge.GravitonCubic
open Real Filter Finset
open scoped Topology BigOperators
open AdS5CFT4.Localization.BlackStringProduct
open AdS5CFT4.Localization.BlackR4Contraction

theorem density_quartic_limit {C:ℝ→WC}{D:WC}{v:ℝ→ℝ}(Z:C 0=0)
    (J:∀a b c d,HasDerivAt (fun t=>C t a b c d) (D a b c d) 0)(V:ContinuousAt v 0):
    Tendsto (fun t=>v t*actualW (C t)/t^4) (𝓝[≠] 0) (𝓝 (v 0*actualW D)):=
  quartic_peano (ι:=Ten) Z J V

theorem actual_vacuum_quartic {L r:ℝ}(lp:0<L)(rp:0<r){C:ℝ→WC}{D:WC}{v:ℝ→ℝ}
    (Z:C 0=tenC L 0 r)(J:∀a b c d,HasDerivAt (fun t=>C t a b c d) (D a b c d) 0)
    (V:ContinuousAt v 0):
    Tendsto (fun t=>v t*actualW (C t)/t^4) (𝓝[≠] 0) (𝓝 (v 0*actualW D)):=
  density_quartic_limit (Z.trans (actual_vacuum_Weyl lp rp)) J V

theorem lower_coefficients_zero {L r:ℝ}(lp:0<L)(rp:0<r){C:ℝ→WC}{D:WC}{v:ℝ→ℝ}
    (Z:C 0=tenC L 0 r)(J:∀a b c d,HasDerivAt (fun t=>C t a b c d) (D a b c d) 0)
    (V:ContinuousAt v 0)(k:ℕ)(hk:k<4):
    Tendsto (fun t=>v t*actualW (C t)/t^k) (𝓝[≠] 0) (𝓝 0):=
  quartic_lower_vanish (ι:=Ten) (Z.trans (actual_vacuum_Weyl lp rp)) J V k hk

#print axioms actual_vacuum_Weyl
#print axioms actual_vacuum_quartic
#print axioms lower_coefficients_zero
end AdS5CFT4.Gauge.GravitonCubic

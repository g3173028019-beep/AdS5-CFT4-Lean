import AdS5CFT4.Moduli.D3MultiFluxLimits
import AdS5CFT4.Moduli.D3MultiThroatScales
import AdS5CFT4.Moduli.D3Newton

/-! Quantize the *measured fluxes* of actual finite, separated D3 centres.
The D3 charge and the radius of each scaled limiting metric are obtained
from these independent flux measurements. The far end of the decoupled
geometry carries the sum of charges. No assumption that the zero-mode
Einstein-Hilbert coefficient is unmodified in the intervening, nonround
multi-throat region is made. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Finset Filter Set
open scoped Topology BigOperators

theorem measured_near_charge {K:ℕ}{gs α:ℝ}(gp:0<gs)(h:ℝ)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(j:Fin K)(sep:Function.Injective P)(m:ℕ):
    Tendsto (fun e:ℝ=>fluxAround gs h P Q (P j) e) (𝓝[>]0)
      (𝓝 ((2*Real.pi)^4*α^2*m)) ↔ Q j=d3Charge gs α m:=by
  have n:=near_flux_limit gs h P Q j sep
  constructor
  · intro q
    have E:=tendsto_nhds_unique n q
    have M:magneticFiveFlux gs 1 (Q j) 1=(2*Real.pi)^4*α^2*m:=by
      rw [integrated_five_flux gs 1 (Q j) zero_lt_one];exact E
    have q:= (quantized_flux_iff_charge gp (r:=1) zero_lt_one 1 (Q j) m).mp M
    rw [q,d3Charge];ring
  · intro q
    convert n using 2
    rw [q,d3Charge]
    field_simp [gp.ne'] <;>ring

theorem charge_sum {K:ℕ}(gs α:ℝ)(m:Fin K→ℕ):
    (∑a:Fin K,d3Charge gs α (m a))=d3Charge gs α (∑a,m a):=by
  simp [d3Charge,mul_sum,Nat.cast_sum]

theorem measured_far_charge {K:ℕ}{gs α:ℝ}(gp:0<gs)
    (P:Fin K→D3Transverse)(Q:Fin K→ℝ)(m:Fin K→ℕ)
    (charge:∀a,Q a=d3Charge gs α (m a)):
    Tendsto (fun e:ℝ=>fluxAround gs 0 P Q 0 e⁻¹) (𝓝[>]0)
      (𝓝 ((2*Real.pi)^4*α^2*(↑(∑a,m a):ℝ))):=by
  convert far_flux_limit gs P Q using 2
  simp_rw [charge]
  rw [charge_sum,d3Charge]
  field_simp [gp.ne'] <;>ring

def chargedRadius(gs α:ℝ)(m:ℕ):ℝ:=Real.sqrt (Real.sqrt (d3Charge gs α m))

theorem chargedRadius_pos {gs α:ℝ}(gp:0<gs)(ap:0<α){m:ℕ}(mp:0<m):
    0<chargedRadius gs α m:=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 (d3Charge_positive gp ap mp))

theorem chargedRadius_four {gs α:ℝ}(gp:0<gs)(ap:0<α)(m:ℕ):
    (chargedRadius gs α m)^4=d3Charge gs α m:=by
  unfold chargedRadius
  rw [show (Real.sqrt (Real.sqrt (d3Charge gs α m)))^4 =
      ((Real.sqrt (Real.sqrt (d3Charge gs α m)))^2)^2 by ring,
    Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (by unfold d3Charge; positivity)]

theorem physical_radius_flux {gs α:ℝ}(gp:0<gs)(ap:0<α)(m:ℕ):
    magneticFiveFlux gs 1 ((chargedRadius gs α m)^4) 1=(2*Real.pi)^4*α^2*m:=by
  apply (quantized_flux_iff_charge gp zero_lt_one 1 ((chargedRadius gs α m)^4) m).mpr
  rw [chargedRadius_four gp ap,d3Charge]
  ring

theorem each_EH_anomaly {gs α G10:ℝ}(gp:0<gs)(ap:0<α)(Gpos:0<G10)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4){m:ℕ}(mp:0<m):
    let L:=chargedRadius gs α m
    let G5:=G10/(Real.pi^3*L^5)
    EHZeroModeMatches L G10 G5 ∧ Real.pi*L^3/(8*G5)=(m:ℝ)^2/4:=by
  dsimp
  have Lp:=chargedRadius_pos gp ap mp
  have G5p:0<G10/(Real.pi^3*(chargedRadius gs α m)^5):=by positivity
  have M:EHZeroModeMatches (chargedRadius gs α m) G10
      (G10/(Real.pi^3*(chargedRadius gs α m)^5)):=
    (EHZeroMode_iff_newton Lp Gpos G5p).mpr rfl
  exact ⟨M,D3_five_newton_factor gp ap Lp Gpos G5p zero_lt_one m
    (physical_radius_flux gp ap m) iib M⟩

/-- Independent geometric endpoint central-charge coefficient at the
Einstein level. This does not define the 5d Newton constant along a
general multicentre geometry; every radius here is a round local
scaled throat with its separately integrated angular zero mode. -/
def throatEinsteinA(gs α G10:ℝ)(m:ℕ):ℝ:=
    let L:=chargedRadius gs α m
    Real.pi*L^3/(8*(G10/(Real.pi^3*L^5)))

theorem throatEinsteinA_eq {gs α G10:ℝ}(gp:0<gs)(ap:0<α)(Gpos:0<G10)
    (iib:16*Real.pi*G10=(2*Real.pi)^7*gs^2*α^4){m:ℕ}(mp:0<m):
    throatEinsteinA gs α G10 m=(m:ℝ)^2/4:=(each_EH_anomaly gp ap Gpos iib mp).2

#print axioms measured_near_charge
#print axioms measured_far_charge
#print axioms physical_radius_flux
#print axioms each_EH_anomaly
end AdS5CFT4.Moduli.Multi

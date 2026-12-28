import AdS5CFT4.Moduli.D3PureThroatMode
import AdS5CFT4.Moduli.D3ClusterCharges
import AdS5CFT4.Moduli.D3ClusterColour
/-! Source-normalized isolated throat spectral flux, integrated against
the actual round S5 measure, and finite sum of such local channels.
Dividing by the unit plane-wave current ω gives the local absorption
coefficient if matched with unit incident source. This is not a
constructed scattering solution of the non-spherical full exterior. -/
noncomputable section
open Complex Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators
namespace AdS5CFT4.Moduli.Absorb.Throat
open AdS5CFT4.Moduli.Multi
def channelCross(L ω r:ℝ):ℝ:=
 (∫_ : FiveSphere,(inwardRadialFlux (ω*L^2) r).re ∂sphereMeasure)/ω
theorem actual_channel_cross{L ω r:ℝ}(hL:0<L)(hw:0<ω)(hr:0<r):
 channelCross L ω r=π^4*L^8*ω^3/8:=by
 unfold channelCross
 rw [actual_throat_inward_flux (mul_pos hw (pow_pos hL _)) hr]
 have E:((Real.pi/8:ℂ)*((ω*L^2:ℝ):ℂ)^4).re=Real.pi/8*(ω*L^2)^4:=by
  rw [←Complex.ofReal_pow,show (Real.pi/8:ℂ)=((Real.pi/8:ℝ):ℂ) by push_cast <;> rfl,←Complex.ofReal_mul,Complex.ofReal_re]
 rw [E]
 simp only [integral_const,smul_eq_mul,fiveSphere_area]
 field_simp [hw.ne'] <;>ring
theorem actual_charge_channel{gs α κ ω r:ℝ}(gp:0<gs)(ap:0<α)(hw:0<ω)(hr:0<r)
 (iib:2*κ^2=(2*π)^7*gs^2*α^4){m:ℕ}(mp:0<m):
 channelCross (chargedRadius gs α m) ω r=(m:ℝ)^2*κ^2*ω^3/(32*π):=by
 rw [actual_channel_cross (chargedRadius_pos gp ap mp) hw hr,
    show (chargedRadius gs α m)^8=((chargedRadius gs α m)^4)^2 by ring,
    chargedRadius_four gp ap m,d3Charge]
 have E:κ^2=64*π^7*gs^2*α^4:=by linear_combination iib/2
 rw [E]
 field_simp [Real.pi_ne_zero] <;>ring
def localChannelSum{K:ℕ}(gs α:ℝ)(m:Fin K→ℕ)(ω:ℝ)(r:Fin K→ℝ):ℝ:=
 ∑j:Fin K,channelCross (chargedRadius gs α (m j)) ω (r j)
theorem actual_local_channels{K:ℕ}{gs α κ ω:ℝ}(gp:0<gs)(ap:0<α)(hw:0<ω)
 (iib:2*κ^2=(2*π)^7*gs^2*α^4)(m:Fin K→ℕ)(mp:∀j,0<m j)(r:Fin K→ℝ)(hr:∀j,0<r j):
 localChannelSum gs α m ω r=(rankSquares m:ℝ)*κ^2*ω^3/(32*π):=by
 unfold localChannelSum
 simp_rw [fun j=>actual_charge_channel gp ap hw (hr j) iib (mp j)]
 simp [rankSquares,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
theorem missing_cross_colour{K:ℕ}{gs α κ ω:ℝ}(gp:0<gs)(ap:0<α)(hw:0<ω)
 (iib:2*κ^2=(2*π)^7*gs^2*α^4)(m:Fin K→ℕ)(mp:∀j,0<m j)(kp:0<K)
 (r:Fin K→ℝ)(hr:∀j,0<r j)(R:ℝ)(hR:0<R):
 channelCross (chargedRadius gs α (rankTotal m)) ω R-localChannelSum gs α m ω r=
 (Fintype.card (CrossBlock m):ℝ)*κ^2*ω^3/(32*π):=by
 have hn:0<rankTotal m:=by
  exact (mp ⟨0,kp⟩).trans_le (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ _))
 have E:(Fintype.card (CrossBlock m):ℝ)+(rankSquares m:ℝ)=(rankTotal m:ℝ)^2:=by
  exact_mod_cast actual_cross_card m
 rw [actual_charge_channel gp ap hw hR iib hn,actual_local_channels gp ap hw iib m mp r hr]
 linear_combination -(κ^2*ω^3/(32*π))*E
#print axioms actual_channel_cross
#print axioms actual_local_channels
#print axioms missing_cross_colour
end AdS5CFT4.Moduli.Absorb.Throat

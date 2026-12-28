import AdS5CFT4.Gauge.OrdinaryChargeCumulant
import AdS5CFT4.Gauge.OrdinaryChargeBulk
import AdS5CFT4.Protected.RCurrentNormalization
/-! Free and classical-gravity q=1 sphere charge variance in the
same unit SO(2) generator. Scalar packing and Weyl charges are
the independently measured earlier 4d normalization, and KK
coupling is the independently derived D3 flux normalization.
This is a matched selected quadratic response, not equality of
full charged moments at finite/interacting N. -/
noncomputable section
namespace AdS5CFT4.Gauge.OrdinaryCharge
open Real Finset
open AdS5CFT4.Protected.Witten.RCurrent (charge)
def physicalGauginoLog(q ν:ℝ):ℝ:=
  scalarShift q ν+∑i:Fin 4,weylShift q (charge i*ν)
theorem independent_charges(q ν:ℝ):physicalGauginoLog q ν=chargedLog q ν:=by
  unfold physicalGauginoLog chargedLog
  norm_num [charge,Fin.sum_univ_four]
  rw [show 1/2*ν=ν/2 by ring,show -(ν/2)= -ν/2 by ring]
  ring
theorem actual_same_charge_q1 {gs α G10 G r:ℝ}(hg:0<gs)(ha:0<α)(h10:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)
    (flux:Moduli.magneticFiveFlux gs 1 ((1:ℝ)^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches 1 G10 G):
    -(deriv (deriv (unitMoment ((N:ℝ)^2) 1)) 0)=
      -(deriv (deriv (bulkMoment (Protected.KK.RVector.inverseCoupling 1 G))) 0):=by
  rw [actual_Rindler_variance,independently_measured_D3 hg ha h10 hG hr N flux iib red]
theorem finite_SU_difference {gs α G10 G r:ℝ}(hg:0<gs)(ha:0<α)(h10:0<G10)
    (hG:0<G)(hr:0<r){N:ℕ}(hN:0<N)
    (flux:Moduli.magneticFiveFlux gs 1 ((1:ℝ)^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches 1 G10 G):
    -(deriv (deriv (bulkMoment (Protected.KK.RVector.inverseCoupling 1 G))) 0)+
      deriv (deriv (unitMoment ((N^2-1:ℕ):ℝ) 1)) 0=1/(8*π^3):=by
  have E:=actual_Rindler_variance ((N^2-1:ℕ):ℝ)
  rw [independently_measured_D3 hg ha h10 hG hr N flux iib red]
  have P:1≤N^2:=Nat.one_le_pow _ _ hN
  simp only [Nat.cast_sub P,Nat.cast_pow,Nat.cast_one] at E ⊢
  rw [neg_eq_iff_eq_neg.mp E]
  ring
theorem actual_free_CJ_variance(n:ℕ):
    -(deriv (deriv (unitMoment (n:ℝ) 1)) 0)=π/6*Protected.Witten.RCurrent.freeCJ n:=by
  rw [actual_Rindler_variance]
  unfold Protected.Witten.RCurrent.freeCJ
  field_simp [pi_ne_zero];ring
#print axioms independent_charges
#print axioms actual_free_CJ_variance
#print axioms actual_same_charge_q1
#print axioms finite_SU_difference
end AdS5CFT4.Gauge.OrdinaryCharge

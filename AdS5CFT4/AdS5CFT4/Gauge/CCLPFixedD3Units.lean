import AdS5CFT4.Gauge.CCLPFixedReadout
import AdS5CFT4.Moduli.D3Newton
/-! Restore radius dimensions and bind the selected true near-extremal
thermal coefficient to the independently quantized IIB five-form and
Einstein zero-mode normalization. Dimensionless spin a=a_phys/L,
dimensionless Newton G=G₅/L³, temperature T_dimless=L T_phys. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPFixed
open Real AdS5CFT4.Moduli

def physicalHeat(L G5 a:ℝ):ℝ:=L*heatSlope (G5/L^3) a

theorem radius_units {L G5 a:ℝ}(Lp:0<L)(Gp:0<G5)(ap:0<a)(au:a<1):
    physicalHeat L G5 a=π^3*L^4*a^2*(3-a)/(G5*(1-a)^2*(5*a+1)):=by
  unfold physicalHeat heatSlope
  field_simp [Lp.ne',Gp.ne',show 1-a≠0 by linarith,show 5*a+1≠0 by positivity]

theorem actual_D3_near_BPS_coefficient {gs α L G10 G5 r a:ℝ}
    (hg:0<gs)(hα:0<α)(hL:0<L)(h10:0<G10)(h5:0<G5)(hr:0<r)(ap:0<a)(au:a<1)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:EHZeroModeMatches L G10 G5):
    physicalHeat L G5 a=2*π^2*L*(N:ℝ)^2*a^2*(3-a)/((1-a)^2*(5*a+1)):=by
  have H:=D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  rw [radius_units hL h5 ap au]
  have F:π*L^3/G5=2*(N:ℝ)^2:=by
    calc
      _=8*(π*L^3/(8*G5)):=by ring
      _=_:=by rw [H];ring
  calc
    _=(π*L^3/G5)*(π^2*L*a^2*(3-a)/((1-a)^2*(5*a+1))) :=by field_simp [h5.ne',show 1-a≠0 by linarith,show 5*a+1≠0 by positivity]
    _=_:=by rw [F];ring

#print axioms actual_D3_near_BPS_coefficient
end AdS5CFT4.Gauge.CCLPFixed

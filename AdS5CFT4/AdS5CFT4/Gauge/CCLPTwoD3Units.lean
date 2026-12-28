import AdS5CFT4.Gauge.CCLPTwoReadout
import AdS5CFT4.Moduli.D3Newton
/-! Independent D3 flux/Newton normalizes the arbitrary two-spin
fixed-charge near-BPS heat slope. In physical units a,b are the
dimensionless rotations divided by L, G_5 dimensional Newton. -/
noncomputable section
namespace AdS5CFT4.Gauge.CCLPTwoFixed
open Real AdS5CFT4.Moduli
def physicalHeat(L G5 a b:ℝ):ℝ:=L*heatSlope (G5/L^3) a b
theorem radius_units {L G5 a b:ℝ}(Lp:0<L)(Gp:0<G5)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1):
    physicalHeat L G5 a b=π^3*L^4*(a+b)^2*B0 a b/(4*G5*(1-a)*(1-b)*C0 a b):=by
  have Cp:0<C0 a b:=by have h:=base_x_pos ap bp;unfold C0;positivity
  unfold physicalHeat heatSlope
  field_simp [Lp.ne',Gp.ne',Cp.ne',show 1-a≠0 by linarith,show 1-b≠0 by linarith]

theorem D3_physical_heat {gs α L G10 G5 r a b:ℝ}(hg:0<gs)(hα:0<α)(hL:0<L)(h10:0<G10)
    (h5:0<G5)(hr:0<r)(ap:0<a)(au:a<1)(bp:0<b)(bu:b<1)(N:ℕ)
    (quantized:magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)
    (reduced:EHZeroModeMatches L G10 G5):
    physicalHeat L G5 a b=π^2*L*(N:ℝ)^2*(a+b)^2*B0 a b/(2*(1-a)*(1-b)*C0 a b):=by
  have Cp:0<C0 a b:=by have h:=base_x_pos ap bp;unfold C0;positivity
  have H:=D3_five_newton_factor hg hα hL h10 h5 hr N quantized iib reduced
  rw [radius_units hL h5 ap au bp bu]
  calc
    _=(π*L^3/(8*G5))*(2*π^2*L*(a+b)^2*B0 a b/((1-a)*(1-b)*C0 a b)) :=by
      field_simp [h5.ne',Cp.ne',show 1-a≠0 by linarith,show 1-b≠0 by linarith] <;>ring
    _=_:=by rw [H];field_simp [Cp.ne',show 1-a≠0 by linarith,show 1-b≠0 by linarith] <;>ring
#print axioms D3_physical_heat
end AdS5CFT4.Gauge.CCLPTwoFixed

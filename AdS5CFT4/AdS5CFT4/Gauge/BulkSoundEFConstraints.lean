import AdS5CFT4.Gauge.BulkSoundEFRaw
/-! Radial EF Einstein equations computed from the actual raised
connection variation. The area trace decouples exactly, and the
remaining two equations have no lapse denominator. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF

def radialTrace(r:ℂ)(U W:Jet):ℂ:= -W.C/2-W.D-(U.C+2*U.D)/r
def radialTime(r s p:ℂ)(J U W:Jet):ℂ:=
  p*U.B/2+p*J.B/r+r^2*W.A/2+7*r*U.A/2-
  (r+s+1/r^3)*(U.D+U.C/2)+4*J.A-s*(J.C/2+J.D)/r
def radialLong(r p:ℂ)(U W:Jet):ℂ:=
  -p*U.D+r^2*W.B/2+5*r*U.B/2

local macro "raw_row" : tactic => `(tactic|
  (norm_num [ein,S,connVar,connVarPart,raiseI,raiseDerivative,connLow,connLowPart,
    lowVar,lowVarPart,hPart,hSecond,h,hr,hrr,component,freq,Γ,Γd,F,Fd,Fdd,
    radialTrace,radialTime,radialLong] <;>field_simp [*] <;>ring))

set_option maxHeartbeats 600000 in
theorem rr_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 1 1=radialTrace r U W:=by raw_row

set_option maxHeartbeats 600000 in
theorem rv_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 1 0=radialTime r s p J U W:=by raw_row

set_option maxHeartbeats 600000 in
theorem rz_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 1 2=radialLong r p U W:=by raw_row

#print axioms rr_row
#print axioms rv_row
#print axioms rz_row
end AdS5CFT4.Gauge.BulkSound.EF

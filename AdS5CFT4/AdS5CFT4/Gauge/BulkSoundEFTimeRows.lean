import AdS5CFT4.Gauge.BulkSoundEFConstraints
/-! Direct original vv and vz rows, with both transverse directions
and no Schwarzschild 1/f singularity, including at the horizon. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF

def timeTime(r s p:ℂ)(J U W:Jet):ℂ:=
  (1-r^4)*W.A/2+(-7*r^3/2+7/(2*r))*U.A+
  (r^3-1/r^5)*(U.C/2+U.D)+(-p*r+p*s-p/r^3)*J.B+
  (r*s-s^2+s/r^3)*(J.C/2+J.D)+(-p^2/2-4*r^2+3*r*s/2+4/r^2)*J.A
def timeLong(r s p:ℂ)(J U W:Jet):ℂ:=
  p*r^2*U.A/2+3*p*r*J.A/2-p*s*J.D+
  (1-r^4)*W.B/2+(-5*r^3/2-r^2*s/2+5/(2*r))*U.B

local macro "raw_row" : tactic => `(tactic|
  (norm_num [ein,S,connVar,connVarPart,raiseI,raiseDerivative,connLow,connLowPart,
    lowVar,lowVarPart,hPart,hSecond,h,hr,hrr,component,freq,Γ,Γd,F,Fd,Fdd,
    timeTime,timeLong] <;>field_simp [*] <;>ring))

set_option maxHeartbeats 700000 in
theorem vv_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 0 0=timeTime r s p J U W:=by raw_row

set_option maxHeartbeats 700000 in
theorem vz_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 0 2=timeLong r s p J U W:=by raw_row

#print axioms vv_row
#print axioms vz_row
end AdS5CFT4.Gauge.BulkSound.EF

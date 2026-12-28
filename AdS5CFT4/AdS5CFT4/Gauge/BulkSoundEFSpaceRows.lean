import AdS5CFT4.Gauge.BulkSoundEFTimeRows
/-! Longitudinal and single-transverse physical EF Einstein rows.
The full transverse trace counts this row twice. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.EF

def longLong(r s p:ℂ)(J U W:Jet):ℂ:=
  p*r^2*U.B+4*p*r*J.B+r^3*U.A+4*r^2*J.A-2*r*s*J.C+
  (1-r^4)*W.C/2+(-p^2-r*s)*J.D+
  (-r^3+1/r)*U.D+(-3*r^3-r^2*s+1/r)*U.C
def transverse(r s p:ℂ)(J U W:Jet):ℂ:=
  p*r*J.B+r^3*U.A+4*r^2*J.A-r*s*J.C/2+
  (1-r^4)*W.D/2+(-p^2/2-5*r*s/2)*J.D+
  (-r^3/2+1/(2*r))*U.C+(-7*r^3/2-r^2*s+3/(2*r))*U.D

local macro "raw_row" : tactic => `(tactic|
  (norm_num [ein,S,connVar,connVarPart,raiseI,raiseDerivative,connLow,connLowPart,
    lowVar,lowVarPart,hPart,hSecond,h,hr,hrr,component,freq,Γ,Γd,F,Fd,Fdd,
    longLong,transverse] <;>field_simp [*] <;>ring))

set_option maxHeartbeats 700000 in
theorem zz_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 2 2=longLong r s p J U W:=by raw_row

set_option maxHeartbeats 700000 in
theorem xx_row {r:ℂ}(rn:r≠0)(s p:ℂ)(J U W:Jet):
    ein r s p J U W 3 3=transverse r s p J U W:=by raw_row

#print axioms zz_row
#print axioms xx_row
end AdS5CFT4.Gauge.BulkSound.EF

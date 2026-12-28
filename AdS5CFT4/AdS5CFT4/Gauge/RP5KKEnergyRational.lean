import AdS5CFT4.Gauge.RP5KKEnergySum
import AdS5CFT4.Gauge.RP5KKPrimaryRational
/-! Exact rational common-energy trace and finite-part
normalization from literal projected 10d KK characters. -/
noncomputable section
namespace AdS5CFT4.Gauge.RP5KK
open Real
def polyW(y:ℝ):ℝ:=10*y^16+30*y^15+67*y^14+120*y^13+241*y^12+324*y^11+429*y^10+
    486*y^9+570*y^8+486*y^7+429*y^6+324*y^5+241*y^4+120*y^3+67*y^2+30*y+10
theorem actualW(y:ℝ):polyW y=y^2*(1+y^2)*polyU y-polyV y:=by
  unfold polyW polyU polyV;ring
def denom(y:ℝ):ℝ:=(1+y)^10*(1+y^2)^6
theorem energy_closed {y:ℝ}(hy:0<y)(hy1:y<1):
    totalEnergy y=2*y^4*polyW y/((1-y)^2*denom y):=by
  have A:=primary_closed hy hy1
  rw [actual_total_sum hy hy1,A.1,A.2,actualW]
  rw [show 1-y^2=(1-y)*(1+y) by ring]
  unfold denom
  field_simp [(sub_pos.mpr hy1).ne',show 1+y≠0 by positivity,show 1+y^2≠0 by positivity]
  ring
def pole:ℝ:=249/2048
def remPoly(y:ℝ):ℝ:= -y*(249*y^20+2988*y^19+18426*y^18+37724*y^17+57397*y^16+
    82016*y^15+154200*y^14+143616*y^13+143058*y^12+143256*y^11+219996*y^10+
    143256*y^9+143058*y^8+143616*y^7+154200*y^6+82016*y^5+57397*y^4+
    37724*y^3+18426*y^2+2988*y+249)/2048
theorem exact_division(y:ℝ):
    2*y^4*polyW y=pole*y*denom y+(1-y)^2*remPoly y:=by
  unfold polyW pole denom remPoly
  ring
theorem energy_remainder {y:ℝ}(hy:0<y)(hy1:y<1):
    totalEnergy y-pole*y/(1-y)^2=remPoly y/denom y:=by
  rw [energy_closed hy hy1,exact_division]
  have G:denom y≠0:=by unfold denom;positivity
  field_simp [(sub_pos.mpr hy1).ne',G]
  ring
theorem remainder_at_one:remPoly 1/denom 1= -109/8192:=by
  norm_num [remPoly,denom]
#print axioms energy_closed
#print axioms exact_division
#print axioms energy_remainder
end AdS5CFT4.Gauge.RP5KK

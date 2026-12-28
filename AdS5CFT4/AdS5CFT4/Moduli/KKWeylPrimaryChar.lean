import AdS5CFT4.Moduli.KKWeylField
/-! Signed primary character and actual twice-energy numerator.
The exponent y^{2p+shift} is normalized by y^{2p}; the descendant
factor is not yet included. We count every supplied short multiplet
and the same null-descendant ghosts, with both the Witten spectrum
and the raw energy shift rather than the pre-evaluated KK Casimir
polynomial. The formulas are exact symbolic polynomial sums. -/
noncomputable section
namespace AdS5CFT4.Moduli.KKWeyl

def signedWeight (p:ℕ)(r:Row)(d e:ℕ):ℝ:=
  ((multiplicity p r*spinTrace d e:ℚ):ℝ)

def primaryRow(p:ℕ)(y:ℝ)(r:Row):ℝ:=
  signedWeight p r r.dL r.dR*y^r.shiftHalf -
  if p=2 ∧ r.gaugeAtTwo=true then
    signedWeight p r (r.dL-1) (r.dR-1)*y^(r.shiftHalf+2)
  else 0

def primaryEnergyRow(p:ℕ)(y:ℝ)(r:Row):ℝ:=
  signedWeight p r r.dL r.dR*(2*(p:ℝ)+r.shiftHalf)*y^r.shiftHalf -
  if p=2 ∧ r.gaugeAtTwo=true then
    signedWeight p r (r.dL-1) (r.dR-1)*(2*(p:ℝ)+r.shiftHalf+2)*y^(r.shiftHalf+2)
  else 0

def primaryChar(p:ℕ)(y:ℝ):ℝ:=((rowsAt p).map (primaryRow p y)).sum

def primaryEnergy(p:ℕ)(y:ℝ):ℝ:=((rowsAt p).map (primaryEnergyRow p y)).sum

def A0(y:ℝ):ℝ:=(y-3)*(y-1)^4*(y^3-9*y^2+35*y-35)
def A1(y:ℝ):ℝ:=(y-1)^5*(7*y^3-65*y^2+211*y-213)/3
def A2(y:ℝ):ℝ:=(y-1)^6*(23*y^2-142*y+215)/12
def A3(y:ℝ):ℝ:=2*(y-3)*(y-1)^7/3
def A4(y:ℝ):ℝ:=(y-1)^8/12

def B0(y:ℝ):ℝ:=8*(y-1)^3*(2*y^5-24*y^4+125*y^3-305*y^2+315*y-105)
def B1(y:ℝ):ℝ:=2*(y-1)^4*(59*y^4-562*y^3+1988*y^2-2754*y+1167)/3
def B2(y:ℝ):ℝ:=2*(y-1)^5*(53*y^3-360*y^2+747*y-428)/3
def B3(y:ℝ):ℝ:=(y-1)^6*(87*y^2-358*y+311)/6
def B4(y:ℝ):ℝ:=2*(y-1)^7*(4*y-7)/3
def B5(y:ℝ):ℝ:=(y-1)^8/6

theorem primary_two(y:ℝ):
    primaryChar 2 y= -4*(y-1)^4*(y^2-5) ∧
    primaryEnergy 2 y= -8*(y-1)^3*(5*y^3-3*y^2-20*y+10):=by
  constructor <;> norm_num [primaryChar,primaryEnergy,rowsAt,fromTwo,primaryRow,
    primaryEnergyRow,signedWeight,multiplicity,su4Dimension,spinTrace] <;> ring

theorem primary_three(y:ℝ):
    primaryChar 3 y=2*(y-5)*(y-1)^4*(3*y-5) ∧
    primaryEnergy 3 y=4*(y-1)^3*(18*y^3-122*y^2+195*y-75):=by
  constructor <;> norm_num [primaryChar,primaryEnergy,rowsAt,fromTwo,fromThree,primaryRow,
    primaryEnergyRow,signedWeight,multiplicity,su4Dimension,spinTrace] <;> ring

theorem primary_massive (n:ℕ)(y:ℝ):
    primaryChar (n+4) y=A4 y*(n:ℝ)^4+A3 y*n^3+A2 y*n^2+A1 y*n+A0 y:=by
  unfold primaryChar
  rw [tower_rows_ge_four (by omega)]
  norm_num [fromTwo,fromThree,fromFour,primaryRow,signedWeight,multiplicity,
    su4Dimension,spinTrace,show n+4≠2 by omega,A0,A1,A2,A3,A4]
  push_cast
  ring

theorem primary_energy_massive (n:ℕ)(y:ℝ):
    primaryEnergy (n+4) y=
      B5 y*(n:ℝ)^5+B4 y*n^4+B3 y*n^3+B2 y*n^2+B1 y*n+B0 y:=by
  unfold primaryEnergy
  rw [tower_rows_ge_four (by omega)]
  norm_num [fromTwo,fromThree,fromFour,primaryEnergyRow,signedWeight,multiplicity,
    su4Dimension,spinTrace,show n+4≠2 by omega,B0,B1,B2,B3,B4,B5]
  push_cast
  ring

#print axioms primary_massive
#print axioms primary_energy_massive
end AdS5CFT4.Moduli.KKWeyl

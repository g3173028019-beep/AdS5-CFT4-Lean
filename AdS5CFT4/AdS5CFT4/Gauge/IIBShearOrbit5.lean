import AdS5CFT4.Gauge.IIBShearDirections
/-! # Exact off-shell curvature polarization on the orthonormal orbit
The integers below contract independently projected Riemann directions;
no shear viscosity, entropy or horizon coefficient is posited. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
def e5 := direction 5 code5
def orbitLinear5:Direction→ℤ | .normal=>1440 | .U=>-1440 | _=>0
theorem linearOrbit5:∀h,L4 BlackStringWeyl.weights (e5 h)=orbitLinear5 h:=by decide +kernel
def orbit5P:Fin 3→ℤ:=![2304,-1152,-1152]
theorem pair5P:∀j:Fin 3,B4 BlackStringWeyl.weights (e5 .P) (e5 (![Direction.P,.Q,.T] j))=orbit5P j:=by decide +kernel
def orbit5Q:Fin 3→ℤ:=![-1152,2304,-1152]
theorem pair5Q:∀j:Fin 3,B4 BlackStringWeyl.weights (e5 .Q) (e5 (![Direction.P,.Q,.T] j))=orbit5Q j:=by decide +kernel
def orbit5T:Fin 3→ℤ:=![-1152,-1152,2304]
theorem pair5T:∀j:Fin 3,B4 BlackStringWeyl.weights (e5 .T) (e5 (![Direction.P,.Q,.T] j))=orbit5T j:=by decide +kernel
#print axioms linearOrbit5
#print axioms pair5T
end AdS5CFT4.Gauge.IIBShear

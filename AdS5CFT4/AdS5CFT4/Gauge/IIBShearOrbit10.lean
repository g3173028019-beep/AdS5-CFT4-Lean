import AdS5CFT4.Gauge.IIBShearDirections
/-! # Exact off-shell curvature polarization on the orthonormal orbit
The integers below contract independently projected Riemann directions;
no shear viscosity, entropy or horizon coefficient is posited. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open AdS5CFT4.Localization
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
def e10 := direction 10 code10
def orbitLinear10:Direction→ℤ | .normal=>8640 | .U=>-8640 | _=>0
theorem linearOrbit10:∀h,L4 BlackStringProduct.extweight (e10 h)=orbitLinear10 h:=by decide +kernel
def orbit10P:Fin 3→ℤ:=![95904,-28512,23328]
theorem pair10P:∀j:Fin 3,B4 BlackStringProduct.extweight (e10 .P) (e10 (![Direction.P,.Q,.T] j))=orbit10P j:=by decide +kernel
def orbit10Q:Fin 3→ℤ:=![-28512,95904,23328]
theorem pair10Q:∀j:Fin 3,B4 BlackStringProduct.extweight (e10 .Q) (e10 (![Direction.P,.Q,.T] j))=orbit10Q j:=by decide +kernel
def orbit10T:Fin 3→ℤ:=![-80352,-80352,95904]
theorem pair10T:∀j:Fin 3,B4 BlackStringProduct.extweight (e10 .T) (e10 (![Direction.P,.Q,.T] j))=orbit10T j:=by decide +kernel
#print axioms linearOrbit10
#print axioms pair10T
end AdS5CFT4.Gauge.IIBShear

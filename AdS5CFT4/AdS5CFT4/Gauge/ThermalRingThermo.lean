import AdS5CFT4.Gauge.ThermalRingPhysical
/-! Actual fixed-coupling temperature derivative of the independently
integrated static ring term. The selected contribution obeys the conformal
ε=3P Ward equation in four dimensions. No hard or all-order thermal EOS. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalRing
open Real Set Filter

def ringCoeff(ℓ:ℝ)(N:ℕ):ℝ:=adjDim N*(3+sqrt 2)/(6*π)*(sqrt ℓ)^3

theorem ring_power {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ)(N:ℕ):softRing T ℓ N= -ringCoeff ℓ N*T^4:=by
  rw [actual_nonanalytic Tp Lp N,ringCoeff];ring

theorem temperature_jet {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ)(N:ℕ):
    HasDerivAt (fun t=>softRing t ℓ N) (-4*ringCoeff ℓ N*T^3) T:=by
  have D:HasDerivAt (fun t:ℝ=> -ringCoeff ℓ N*t^4) (-4*ringCoeff ℓ N*T^3) T:=by
    convert (hasDerivAt_pow 4 T).const_mul (-ringCoeff ℓ N) using 1 <;>first | rfl | ring
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds Tp] with t h
  exact ring_power h Lp N

def ringEntropy(T ℓ:ℝ)(N:ℕ):ℝ:= -deriv (fun t=>softRing t ℓ N) T
def ringPressure(T ℓ:ℝ)(N:ℕ):ℝ:= -softRing T ℓ N
def ringEnergy(T ℓ:ℝ)(N:ℕ):ℝ:=softRing T ℓ N+T*ringEntropy T ℓ N

theorem actual_entropy {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ)(N:ℕ):ringEntropy T ℓ N=4*ringCoeff ℓ N*T^3:=by
  rw [ringEntropy,(temperature_jet Tp Lp N).deriv];ring

theorem ring_conformal {T ℓ:ℝ}(Tp:0<T)(Lp:0<ℓ)(N:ℕ):ringEnergy T ℓ N=3*ringPressure T ℓ N:=by
  rw [ringEnergy,ringPressure,actual_entropy Tp Lp N,ring_power Tp Lp N];ring
#print axioms temperature_jet
#print axioms actual_entropy
#print axioms ring_conformal
end AdS5CFT4.Gauge.ThermalRing

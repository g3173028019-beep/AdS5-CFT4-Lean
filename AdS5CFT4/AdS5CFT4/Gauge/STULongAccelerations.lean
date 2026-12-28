import AdS5CFT4.Gauge.STULongCoupledMatter
/-! True scalar second radial acceleration from each exact
weighted divergence equation. This retains metric trace,
all Cartan forces, and coupling to all three electric axions. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex
def freqS(P:ScalarProfile)(r:ℝ):ℂ:=P.s^2/((P.M r).A:ℂ)+P.k^2/((P.M r).C:ℂ)
def scalarAcceleration(P:ScalarProfile)(r:ℝ)(L:ℝ)(F:ℂ):ℂ:=
  ((P.M r).D:ℂ)*(F+freqS P r*P.ψ r)-(L:ℂ)*P.ψD r-
    (P.b r:ℂ)*deriv (tr P) r
theorem scalar_acceleration_iff(P:ScalarProfile)(r L:ℝ)(acc force:ℂ)
    (K:HasDerivAt (ker P) (ker P r*(L:ℂ)) r)(J:HasDerivAt P.ψD acc r):
    reducedLap P r=force↔acc=scalarAcceleration P r L force:=by
  unfold reducedLap scalarAcceleration freqS
  rw [(K.fun_mul J).deriv]
  unfold ker
  have R:((P.M r).ρ:ℂ)≠0:=ofReal_ne_zero.mpr (P.M r).ρpos.ne'
  have D:((P.M r).D:ℂ)≠0:=ofReal_ne_zero.mpr (P.M r).Dpos.ne'
  constructor
  · intro E
    field_simp [R,D] at E
    linear_combination E
  · intro E
    rw [E]
    field_simp [R,D] <;>ring
def axKer(P:Profile)(r:ℝ):ℂ:=(rhoY P r:ℂ)/((P.M r).D:ℂ)
def freqA(P:Profile)(r:ℝ):ℂ:=P.s^2/((P.M r).A:ℂ)+P.k^2/((P.M r).C:ℂ)
def axionAcceleration(P:Profile)(r L:ℝ):ℂ:=
  ((P.M r).D:ℂ)*freqA P r*P.ψ r-(L:ℂ)*P.ψD r-
    ((P.M r).D:ℂ)*(P.q:ℂ)*(P.s*P.tz r/(((P.M r).A:ℂ)*((P.M r).C:ℂ))+
      Complex.I*P.k/((P.M r).C:ℂ)*(dilution P r-P.zz r))
theorem radialCurrent_eq(P:Profile):radialCurrent P=fun r=>axKer P r*P.ψD r:=by
  funext r;unfold radialCurrent axKer;ring
theorem axion_acceleration_iff(P:Profile)(r L:ℝ)(acc:ℂ)
    (K:HasDerivAt (axKer P) (axKer P r*(L:ℂ)) r)(J:HasDerivAt P.ψD acc r):
    residual P r=0↔acc=axionAcceleration P r L:=by
  unfold residual axionAcceleration freqA
  rw [radialCurrent_eq,(K.fun_mul J).deriv]
  unfold axKer
  have D:((P.M r).D:ℂ)≠0:=ofReal_ne_zero.mpr (P.M r).Dpos.ne'
  have R:((rhoY P r):ℂ)≠0:=ofReal_ne_zero.mpr (by unfold rhoY Y;positivity [(P.M r).ρpos])
  constructor
  · intro E
    field_simp [D] at E
    rw [mul_zero] at E
    have F:=(mul_eq_zero.mp E).resolve_left R
    linear_combination F
  · intro E
    rw [E]
    field_simp [D] <;>ring
#print axioms scalar_acceleration_iff
#print axioms axion_acceleration_iff
end AdS5CFT4.Gauge.STULongDual

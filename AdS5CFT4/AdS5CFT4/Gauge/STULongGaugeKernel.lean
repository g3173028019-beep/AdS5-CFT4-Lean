import AdS5CFT4.Gauge.STULongLieMetric
/-! Gauge quotient kernel at nonzero spatial momentum. Every
vanishing six-dimensional invariant class is a true infinitesimal
coordinate shift at the event. Existence of gauge-preserving
radial lifts is a separate ordinary differential system. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex
def zeroLong:LongValue where
  tt:=0;tz:=0;zz:=0;φ:=0;ξ:=0;ψ:=0
theorem zero_addLong(V0:LongValue):addLong zeroLong V0=V0:=by
  cases V0
  simp [addLong,zeroLong,Pi.zero_apply]
theorem gauge_kernel_forward(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue)(hp:P.Bp≠0)(hk:k≠0):
    metricInvariant M B P s k (gaugeShift M B P s k d)=0∧
    (∀i:N,scalarInvariant P (gaugeShift M B P s k d) i=0)∧
    ∀i:N,axionInvariant M B P k (gaugeShift M B P s k d) i=0:=by
  have E:=metric_invariant M B P s k d zeroLong hp
  have F (i:N):=scalar_invariant M B P s k d zeroLong hp i
  have G (i:N):=axion_invariant M B P s k d zeroLong hp hk i
  simp [zero_addLong,metricInvariant,fixT,fixZ,zeroLong] at E
  refine ⟨E,?_,?_⟩
  · intro i
    simpa [zero_addLong,scalarInvariant,zeroLong,Pi.zero_apply] using F i
  · intro i
    simpa [zero_addLong,axionInvariant,fixZ,zeroLong,Pi.zero_apply] using G i
def quotientLift(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(V0:LongValue):DiffeoValue where
  r:=V0.φ/(P.Bp:ℂ)
  z:=fixZ M B P V0/(2*Complex.I*k)
  t:=((M.C:ℂ)*s*(fixZ M B P V0/(2*Complex.I*k))-V0.tz)/((M.A:ℂ)*Complex.I*k)
theorem phi_lift(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(V0:LongValue)(hp:P.Bp≠0):
    (gaugeShift M B P s k (quotientLift M B P s k V0)).φ=V0.φ:=by
  unfold gaugeShift quotientLift
  field_simp [ofReal_ne_zero.mpr hp]
theorem tt_lift(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(V0:LongValue)(hp:P.Bp≠0)(hk:k≠0)
    (I:metricInvariant M B P s k V0=0):
    (gaugeShift M B P s k (quotientLift M B P s k V0)).tt=V0.tt:=by
  have E:fixT M B P V0=2*s*(quotientLift M B P s k V0).t:=by
    unfold quotientLift
    field_simp [ofReal_ne_zero.mpr M.Apos.ne',Complex.I_ne_zero,hk]
    unfold metricInvariant at I
    linear_combination I
  unfold gaugeShift quotientLift
  unfold fixT quotientLift at E
  push_cast at *
  rw [←sub_eq_zero] at E
  field_simp [ofReal_ne_zero.mpr hp,ofReal_ne_zero.mpr M.Apos.ne',Complex.I_ne_zero,hk] at E ⊢
  linear_combination -E
theorem gauge_kernel_backward(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(V0:LongValue)(hp:P.Bp≠0)(hk:k≠0)
    (R:metricInvariant M B P s k V0=0)
    (X:∀i:N,scalarInvariant P V0 i=0)(Y0:∀i:N,axionInvariant M B P k V0 i=0):
    gaugeShift M B P s k (quotientLift M B P s k V0)=V0:=by
  have T:=tt_lift M B P s k V0 hp hk R
  have F:=phi_lift M B P s k V0 hp
  have Z:(gaugeShift M B P s k (quotientLift M B P s k V0)).zz=V0.zz:=by
    unfold gaugeShift quotientLift fixZ
    push_cast
    field_simp [ofReal_ne_zero.mpr hp,Complex.I_ne_zero,hk] <;>ring
  have V1:(gaugeShift M B P s k (quotientLift M B P s k V0)).tz=V0.tz:=by
    unfold gaugeShift quotientLift
    field_simp [ofReal_ne_zero.mpr M.Apos.ne',Complex.I_ne_zero,hk] <;>ring
  have SX:(gaugeShift M B P s k (quotientLift M B P s k V0)).ξ=V0.ξ:=by
    funext i
    unfold gaugeShift quotientLift
    have E:=X i
    unfold scalarInvariant at E
    push_cast at E
    rw [sub_eq_zero] at E
    rw [E];ring
  have SY:(gaugeShift M B P s k (quotientLift M B P s k V0)).ψ=V0.ψ:=by
    funext i
    unfold gaugeShift quotientLift
    have E:=Y0 i
    unfold axionInvariant at E
    rw [sub_eq_zero] at E
    rw [E];ring
  generalize gaugeShift M B P s k (quotientLift M B P s k V0)=W at *
  cases W;cases V0
  simp_all
#print axioms gauge_kernel_forward
#print axioms gauge_kernel_backward
end AdS5CFT4.Gauge.STULongDual

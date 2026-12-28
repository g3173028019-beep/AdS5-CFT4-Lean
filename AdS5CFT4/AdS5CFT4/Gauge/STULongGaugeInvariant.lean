import AdS5CFT4.Gauge.STULongFourierJets
import AdS5CFT4.Gauge.STULongStaticMatter
/-! True local Fourier gauge quotient of the physical longitudinal
system. Three metric/scalar shifts are induced by the three base
coordinate diffeomorphisms; the tracefree Cartan perturbation
contributes two, the axions three, and the metric/breathing one.
No full master-equation decoupling or horizon-global gauge assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex Finset
open scoped BigOperators
structure DiffeoValue where
  r : ℂ
  t : ℂ
  z : ℂ
structure LongValue where
  tt : ℂ
  tz : ℂ
  zz : ℂ
  φ : ℂ
  ξ : CV
  ψ : CV
def gaugeShift(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue):LongValue where
  tt:=(B.A1/M.A:ℝ)*d.r+2*s*d.t
  tz:= -(M.A:ℂ)*Complex.I*k*d.t+(M.C:ℂ)*s*d.z
  zz:=(B.C1/M.C:ℝ)*d.r+2*Complex.I*k*d.z
  φ:=(P.Bp:ℂ)*d.r
  ξ:=fun i=>(P.xp i:ℂ)*d.r
  ψ:=fun i=>(P.q i:ℂ)*d.z
def addLong(U V0:LongValue):LongValue where
  tt:=U.tt+V0.tt
  tz:=U.tz+V0.tz
  zz:=U.zz+V0.zz
  φ:=U.φ+V0.φ
  ξ:=fun i=>U.ξ i+V0.ξ i
  ψ:=fun i=>U.ψ i+V0.ψ i
def fixT(M:Base)(B:BgJet)(P:RadialMatter)(V0:LongValue):ℂ:=
  V0.tt-(B.A1/M.A/P.Bp:ℝ)*V0.φ
def fixZ(M:Base)(B:BgJet)(P:RadialMatter)(V0:LongValue):ℂ:=
  V0.zz-(B.C1/M.C/P.Bp:ℝ)*V0.φ
def scalarInvariant(P:RadialMatter)(V0:LongValue)(i:N):ℂ:=
  V0.ξ i-(P.xp i/P.Bp:ℝ)*V0.φ
def axionInvariant(M:Base)(B:BgJet)(P:RadialMatter)(k:ℂ)(V0:LongValue)(i:N):ℂ:=
  V0.ψ i-(P.q i:ℂ)/(2*Complex.I*k)*fixZ M B P V0
def metricInvariant(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(V0:LongValue):ℂ:=
  (M.A:ℂ)*(Complex.I*k)^2*fixT M B P V0-(M.C:ℂ)*s^2*fixZ M B P V0+2*s*Complex.I*k*V0.tz
theorem fixT_shift(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue)(V0:LongValue)(hp:P.Bp≠0):
    fixT M B P (addLong V0 (gaugeShift M B P s k d))=fixT M B P V0+2*s*d.t:=by
  unfold fixT addLong gaugeShift
  push_cast
  field_simp [ofReal_ne_zero.mpr hp] <;>ring
theorem fixZ_shift(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue)(V0:LongValue)(hp:P.Bp≠0):
    fixZ M B P (addLong V0 (gaugeShift M B P s k d))=fixZ M B P V0+2*Complex.I*k*d.z:=by
  unfold fixZ addLong gaugeShift
  push_cast
  field_simp [ofReal_ne_zero.mpr hp] <;>ring
theorem scalar_invariant(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue)(V0:LongValue)(hp:P.Bp≠0)(i:N):
    scalarInvariant P (addLong V0 (gaugeShift M B P s k d)) i=scalarInvariant P V0 i:=by
  unfold scalarInvariant addLong gaugeShift
  push_cast
  field_simp [ofReal_ne_zero.mpr hp] <;>ring
theorem axion_invariant(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue)(V0:LongValue)(hp:P.Bp≠0)(hk:k≠0)(i:N):
    axionInvariant M B P k (addLong V0 (gaugeShift M B P s k d)) i=axionInvariant M B P k V0 i:=by
  unfold axionInvariant
  rw [fixZ_shift M B P s k d V0 hp]
  unfold addLong gaugeShift
  field_simp [Complex.I_ne_zero,hk] <;>ring
theorem metric_invariant(M:Base)(B:BgJet)(P:RadialMatter)(s k:ℂ)(d:DiffeoValue)(V0:LongValue)(hp:P.Bp≠0):
    metricInvariant M B P s k (addLong V0 (gaugeShift M B P s k d))=metricInvariant M B P s k V0:=by
  unfold metricInvariant
  rw [fixT_shift M B P s k d V0 hp,fixZ_shift M B P s k d V0 hp]
  unfold addLong gaugeShift;ring
#print axioms scalar_invariant
#print axioms axion_invariant
#print axioms metric_invariant
end AdS5CFT4.Gauge.STULongDual

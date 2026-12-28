import AdS5CFT4.Gauge.FLRWBrownYork
import AdS5CFT4.Gauge.EinsteinWeyl
/-! Independent anomaly comparison uses the genuine measured
Lorentzian mixed Ricci matrix of flat FRW and the previously
checked general a=c Einstein holographic anomaly. The Riemann
invariant cancels between the two coefficients, so no Weyl-zero
premise is needed in this equality. A Weyl-flat curvature probe
may separately read off E4=24(a″/a)(a′/a)². -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Matrix Real
open scoped BigOperators
open AdS5CFT4.Gauge.Einstein (BoundaryMatrix ricSq weylSq euler4 anomaly)

def actualRicciMatrix(a v w:ℝ):BoundaryMatrix:=Matrix.diagonal (mixedRicciModel a v w)

theorem measured_Ricci_trace(a v w:ℝ):(actualRicciMatrix a v w).trace=6*(w/a+(v/a)^2):=by
  change scalarRicci a v w=_
  exact measured_scalar a v w

theorem measured_Ricci_squared(a v w:ℝ):
    ricSq (actualRicciMatrix a v w)=9*(w/a)^2+3*(w/a+2*(v/a)^2)^2:=by
  unfold ricSq actualRicciMatrix
  rw [Matrix.diagonal_mul_diagonal]
  norm_num [Matrix.trace,Matrix.diag,mixedRicciModel,Fin.sum_univ_four]
  ring

theorem actual_holographic_anomaly(L v w s:ℝ){G a:ℝ}(gn:G≠0)(an:a≠0):
    anomaly (π*L^3/(8*G)) (π*L^3/(8*G)) s (actualRicciMatrix a v w)=
      -energy L G a v+3*pressure L G a v w:=by
  unfold anomaly weylSq euler4
  rw [measured_Ricci_trace,measured_Ricci_squared]
  unfold energy pressure
  field_simp [gn,an,pi_ne_zero]
  ring

theorem conformally_flat_Euler_from_measured_Ricci(a v w s:ℝ)
    (cw:weylSq s (actualRicciMatrix a v w)=0):
    euler4 s (actualRicciMatrix a v w)=24*(w/a)*(v/a)^2:=by
  unfold weylSq at cw
  unfold euler4
  rw [measured_Ricci_trace,measured_Ricci_squared] at cw ⊢
  nlinarith only [cw]

theorem actual_dS_stress(L H:ℝ){G a:ℝ}(gn:G≠0)(an:a≠0):
    energy L G a (H*a)=3*L^3*H^4/(64*π*G) ∧
      pressure L G a (H*a) (H^2*a)= -(3*L^3*H^4/(64*π*G)):=by
  unfold energy pressure
  constructor <;> field_simp [an,gn,pi_ne_zero] <;>ring

#print axioms measured_Ricci_squared
#print axioms actual_holographic_anomaly
#print axioms conformally_flat_Euler_from_measured_Ricci
#print axioms actual_dS_stress
end AdS5CFT4.Gauge.FLRW

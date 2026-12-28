import AdS5CFT4.Gauge.STULongWarpRicci
import AdS5CFT4.Gauge.STULongMatterMetric
/-! Actual five-dimensional EH density from all Ricci rows, with
the genuine Einstein-frame 3D scalar kinetic −6∂B². The remaining
4□B term is the local total divergence (standard Stokes at fixed
boundary); it is not confused with the dynamical breathing EOM. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULong
open Real Finset
open scoped BigOperators
def curvature3(D:N→N→N→N→ℝ):ℝ:=-baseRic D 0 0+baseRic D 1 1+baseRic D 2 2
def curvature5(B:ℝ)(b:V)(H:V2)(D:N→N→N→N→ℝ):ℝ:=
    ∑i:X,inverse B i i*Ric B b H D i i
theorem actual_curvature5(B:ℝ)(b:V)(H:V2)(D:N→N→N→N→ℝ)(sym:∀a c,H a c=H c a):
    curvature5 B b H D=exp (4*B)*(curvature3 D+4*lap H-6*norm b):=by
  unfold curvature5
  simp_rw [actual_Ric B b H D sym]
  norm_num [RicExpected,liftRic,curvature3,metric,inverse,η,w,δ,grad,norm,Fin.sum_univ_succ]
  have A:exp (-(2*B))*exp (6*B)=exp (4*B):=by rw [←exp_add];congr 1;ring
  rw [←A];ring
theorem actual_EH_density(B:ℝ)(b:V)(H:V2)(D:N→N→N→N→ℝ)(sym:∀a c,H a c=H c a):
    volume B*curvature5 B b H D=curvature3 D+4*lap H-6*norm b:=by
  rw [actual_curvature5 B b H D sym]
  unfold volume
  rw [←mul_assoc,←exp_add,show -4*B+4*B=0 by ring,exp_zero,one_mul]
#print axioms actual_EH_density
end AdS5CFT4.Gauge.STULong

import AdS5CFT4.Gauge.CartanVorticalMetric
/-! Actual derivative of the original boosted EF metric and inverse
candidate at zero angular velocity, with arbitrary near-rest spatial
coordinates. The velocity's normalization and time component have
no linear correction. Rotation is in the normalizable fluid velocity,
not a fixed external shift of boundary metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real AdS5CFT4.Gauge.CartanChiral
open AdS5CFT4.Moduli.Black (lapse)
def velocity1(P:Pnt):One:=![0,0,-P 3,P 2,0]
theorem zero_velocity(P:Pnt):velocity 0 P=![-1,0,0,0,0]:=by
  funext i;fin_cases i <;>norm_num [velocity,speedNorm]
theorem zero_upper(P:Pnt):upperVelocity 0 P=![1,0,0,0,0]:=by
  funext i;fin_cases i <;>norm_num [upperVelocity,speedNorm]
theorem speed_omega_jet(P:Pnt):HasDerivAt (fun ω=>speedNorm ω P) 0 0:=by
  have A:HasDerivAt (fun ω:ℝ=>1+ω^2*((P 2)^2+(P 3)^2)) 0 0:=by
    simpa using (((hasDerivAt_pow 2 (0:ℝ)).mul_const ((P 2)^2+(P 3)^2)).const_add 1)
  exact by simpa [speedNorm] using A.sqrt (by norm_num)
theorem velocity_omega_jet(P:Pnt)(i:Idx):
    HasDerivAt (fun ω=>velocity ω P i) (velocity1 P i) 0:=by
  fin_cases i
  · exact (speed_omega_jet P).neg
  · exact hasDerivAt_const _ _
  · simpa [velocity,velocity1] using (((hasDerivAt_id' (0:ℝ)).neg).mul_const (P 3))
  · simpa [velocity,velocity1] using ((hasDerivAt_id' (0:ℝ)).mul_const (P 2))
  · exact hasDerivAt_const _ _
theorem upper_omega_jet(P:Pnt)(i:Idx):
    HasDerivAt (fun ω=>upperVelocity ω P i) (velocity1 P i) 0:=by
  fin_cases i
  · exact speed_omega_jet P
  · exact hasDerivAt_const _ _
  · simpa [upperVelocity,velocity1] using (((hasDerivAt_id' (0:ℝ)).neg).mul_const (P 3))
  · simpa [upperVelocity,velocity1] using ((hasDerivAt_id' (0:ℝ)).mul_const (P 2))
  · exact hasDerivAt_const _ _
def metric1 (L H:ℝ)(P:Pnt)(i j:Idx):ℝ:=
  ((P 1/L)^2-lapse L H (P 1))*(velocity1 P i*velocity 0 P j+velocity 0 P i*velocity1 P j)-
    velocity1 P i*δ j 1-δ i 1*velocity1 P j
theorem metric_omega_jet(L H:ℝ)(P:Pnt)(i j:Idx):
    HasDerivAt (fun ω=>metric L H ω P i j) (metric1 L H P i j) 0:=by
  unfold metric metric1
  have A:=((velocity_omega_jet P i).const_mul ((P 1/L)^2-lapse L H (P 1))).fun_mul (velocity_omega_jet P j)
  have B:HasDerivAt (fun ω=>δ i 1*velocity ω P j) (δ i 1*velocity1 P j) 0:=(velocity_omega_jet P j).const_mul _
  apply (((A.const_add ((P 1/L)^2*eta i j)).fun_sub ((velocity_omega_jet P i).mul_const (δ j 1))).fun_sub B).congr_deriv
  ring
def inverse1 (L:ℝ)(P:Pnt)(i j:Idx):ℝ:=
  (L/P 1)^2*(upperVelocity 0 P i*velocity1 P j+velocity1 P i*upperVelocity 0 P j)+
    velocity1 P i*δ j 1+δ i 1*velocity1 P j
theorem inverse_omega_jet(L H:ℝ)(P:Pnt)(i j:Idx):
    HasDerivAt (fun ω=>inverse L H ω P i j) (inverse1 L P i j) 0:=by
  unfold inverse inverse1
  have A:=(((upper_omega_jet P i).fun_mul (upper_omega_jet P j)).const_add (eta i j)).const_mul ((L/P 1)^2)
  apply ((((A.fun_add ((upper_omega_jet P i).mul_const (δ j 1))).fun_add ((upper_omega_jet P j).const_mul (δ i 1))).add_const
    (lapse L H (P 1)*δ i 1*δ j 1)).congr_deriv)
  ring
theorem linear_ti (L H:ℝ)(P:Pnt)(i:Idx)(hi:i≠0)(hr:i≠1):
    metric1 L H P 0 i=(lapse L H (P 1)-(P 1/L)^2)*velocity1 P i:=by
  unfold metric1
  rw [zero_velocity]
  have e:(velocity1 P 0)=0:=rfl
  rw [e]
  norm_num [δ,hi,hr]
  ring
theorem actual_normalizable_rotation {L H:ℝ}(lp:0<L)(P:Pnt)(i:Idx)(hi:i≠0)(hr:i≠1):
    metric1 L H P 0 i= -(H^4/(L^2*(P 1)^2))*velocity1 P i:=by
  rw [linear_ti L H P i hi hr]
  unfold lapse
  ring
#print axioms metric_omega_jet
#print axioms actual_normalizable_rotation
end AdS5CFT4.Gauge.CartanVortical

import AdS5CFT4.Gauge.CurrentHorizonGrowth
import AdS5CFT4.Gauge.TensorHorizonAnalyticResidual
/-! Evaluate the exact Maxwell residual using already established
generic power-series value/derivative theorems. Real positive x near
the horizon is contained in this actual complex analytic disk. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentHorizon
open Complex PowerSeries Filter Set
open scoped PowerSeries Topology
open AdS5CFT4.Gauge.TensorMomentum.Frobenius
  (SumValue seriesValue sv_C sv_X sv_Xpow sv_add sv_sub actual_series_two_derivatives
   value_summable derivative_bound)
theorem actual_residual_value {z a b c q κ:ℂ}{Y:ℂ⟦X⟧}
    (A:SumValue z Y a)(D:SumValue z (derivative Y) b)(DD:SumValue z (derivative (derivative Y)) c):
    SumValue z (residual q κ Y) (horizonRow q κ z a b c):=by
  have P1:=sv_C (-10) (sv_Xpow 2 DD)
  have P2:=sv_C 10 (sv_Xpow 3 DD)
  have P3:=sv_C 5 (sv_Xpow 4 DD)
  have P4:=sv_Xpow 5 DD
  have Q1:=sv_C (-12-2*q) (sv_X D)
  have Q2:=sv_C 18 (sv_Xpow 2 D)
  have Q3:=sv_C 12 (sv_Xpow 3 D)
  have Q4:=sv_C 3 (sv_Xpow 4 D)
  have R1:=sv_C (q-κ) A
  have R2:=sv_C κ (sv_X A)
  have G:=sv_add (sv_add (sv_C 4 (sv_X DD)) (sv_C (4+2*q) D))
    (sv_add (sv_add (sv_add (sv_sub (sv_add P1 P2) P3) P4)
      (sv_add (sv_sub (sv_add Q1 Q2) Q3) Q4)) (sv_add R1 R2))
  unfold residual lowerOp AdS5CFT4.Gauge.TensorMomentum.Frobenius.lowP lowQ lowR
  simp only [add_mul,sub_mul,mul_assoc]
  convert G using 1
  unfold horizonRow P Q R;ring
theorem actual_local_solution {n:ℕ}(κ:ℂ)(Y:ℂ⟦X⟧)
    (E:residual (horizonQ n) κ Y=0):
    ∃r:ℝ,0<r∧∀z:ℂ,‖z‖<r→
      HasDerivAt (seriesValue Y) (seriesValue (derivative Y) z) z∧
      HasDerivAt (seriesValue (derivative Y)) (seriesValue (derivative (derivative Y)) z) z∧
      horizonRow (horizonQ n) κ z (seriesValue Y z) (seriesValue (derivative Y) z)
        (seriesValue (derivative (derivative Y)) z)=0:=by
  obtain ⟨D,S,p,s,B⟩:=actual_exponential κ Y E
  have ps:0<S:=by linarith
  refine ⟨1/(8*S),by positivity,?_⟩
  intro z hz
  have H:=actual_series_two_derivatives p s B hz
  have T:=mul_lt_mul_of_pos_left hz ps
  have V:S*(1/(8*S))=1/8:=by field_simp [ps.ne']
  rw [V] at T
  have X:SumValue z Y (seriesValue Y z):=⟨value_summable p s B (by linarith),rfl⟩
  have X1:SumValue z (derivative Y) (seriesValue (derivative Y) z):=
    ⟨value_summable (D:=D*S) (S:=2*S) (by positivity) (by linarith) (derivative_bound p s B) (by linarith),rfl⟩
  have X2:SumValue z (derivative (derivative Y)) (seriesValue (derivative (derivative Y)) z):=
    ⟨value_summable (D:=D*S*(2*S)) (S:=2*(2*S)) (by positivity) (by linarith)
      (derivative_bound (D:=D*S) (S:=2*S) (by positivity) (by linarith) (derivative_bound p s B)) (by linarith),rfl⟩
  have Z:=(actual_residual_value (q:=horizonQ n) (κ:=κ) X X1 X2).2
  rw [E] at Z
  have Z0:seriesValue 0 z=0:=by simp [seriesValue]
  rw [Z0] at Z
  exact ⟨H.1,H.2,Z.symm⟩
#print axioms actual_residual_value
#print axioms actual_local_solution
end AdS5CFT4.Gauge.CurrentHorizon

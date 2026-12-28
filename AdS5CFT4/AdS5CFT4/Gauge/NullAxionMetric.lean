import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Null RR axion deformation of AdS5, not the earlier
normalizable Kaigorodov vacuum wave. Coordinates z,u,v,x,y.
Literal constant g_uu=Q is sourced by the null axion and
makes the bulk u-circle spacelike while its FG boundary
Killing vector is still null. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Matrix Real Set
-- Local null-coordinate labels (same convention as NullWave); the
-- older physical vacuum-wave leaf is not needed here.
abbrev I:=Fin 5
def delta(i j:I):ℝ:=if i=j then 1 else 0
def eta(i j:I):ℝ:=if (i=1 ∧ j=2)∨(i=2 ∧ j=1) then -1
  else if i=j ∧ i≠1 ∧ i≠2 then 1 else 0
def coordD(f:ℝ→ℝ)(z:ℝ)(a:I):ℝ:=
  if a=0 then deriv f z else deriv (fun _:ℝ=>f z) 0
def metric(L Q z:ℝ)(a b:I):ℝ:=L^2/z^2*eta a b+Q*delta a 1*delta b 1
def inverse(L Q z:ℝ)(a b:I):ℝ:=z^2/L^2*eta a b-Q*z^4/L^4*delta a 2*delta b 2
theorem actual_inverse {L Q z:ℝ}(hl:0<L)(hz:0<z)(a b:I):
    (∑j:I,metric L Q z a j*inverse L Q z j b)=delta a b:=by
  fin_cases a <;>fin_cases b <;>norm_num [metric,inverse,eta,delta,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',hz.ne'] <;>ring
def dMetric(L z:ℝ)(a b:I):ℝ:= -2*L^2/z^3*eta a b
theorem actual_metric_jet {L Q z:ℝ}(hz:0<z)(a b:I):
    HasDerivAt (fun t=>metric L Q t a b) (dMetric L z a b) z:=by
  unfold metric dMetric
  have A:=((hasDerivAt_const z (L^2)).div (hasDerivAt_pow 2 z) (pow_ne_zero _ hz.ne')).mul_const (eta a b)
  apply (A.add_const (Q*delta a 1*delta b 1)).congr_deriv
  field_simp [hz.ne'] <;>ring
theorem actual_partial {L Q z:ℝ}(hz:0<z)(k a b:I):
    coordD (fun t=>metric L Q t a b) z k=delta k 0*dMetric L z a b:=by
  unfold coordD delta
  split_ifs <;>simp [(actual_metric_jet hz a b).deriv]
theorem actual_circle_and_boundary {L Q z:ℝ}(hl:0<L)(hz:0<z):
    metric L Q z 1 1=Q ∧ inverse L Q z 1 1=0 ∧
      (z^2/L^2)*metric L Q z 1 1=Q*z^2/L^2:=by
  norm_num [metric,inverse,eta,delta] <;>ring
#print axioms actual_inverse
#print axioms actual_metric_jet
#print axioms actual_circle_and_boundary
end AdS5CFT4.Gauge.NullAxion

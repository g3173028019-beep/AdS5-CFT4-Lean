import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
/-! Homogeneous normalizable AdS5 gravitational wave in FG gauge.
Coordinates 0=z, 1=x⁺, 2=x⁻, 3,4=transverse. The metric is
L²/z²(dz²−2dx⁺dx⁻+dy²+μz⁴(dx⁺)²). Derivatives and inverse are
computed from this actual metric, not from an assigned stress. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Matrix Real Set
abbrev I:=Fin 5
def delta (i j:I):ℝ:=if i=j then 1 else 0
def eta (i j:I):ℝ:=if (i=1 ∧ j=2)∨(i=2 ∧ j=1) then -1
  else if i=j ∧ i≠1 ∧ i≠2 then 1 else 0
def metric (L μ z:ℝ)(a b:I):ℝ:=
  L^2/z^2*eta a b+μ*L^2*z^2*delta a 1*delta b 1
def inverse (L μ z:ℝ)(a b:I):ℝ:=
  z^2/L^2*eta a b-μ*z^6/L^2*delta a 2*delta b 2
theorem actual_inverse {L μ z:ℝ}(lp:0<L)(zp:0<z)(a b:I):
    (∑k:I,metric L μ z a k*inverse L μ z k b)=delta a b:=by
  fin_cases a <;>fin_cases b <;>norm_num [Fin.sum_univ_succ,metric,inverse,eta,delta] <;>
    field_simp [lp.ne',zp.ne'] <;>ring
def dRadial (L μ z:ℝ)(a b:I):ℝ:=
  -2*L^2/z^3*eta a b+2*μ*L^2*z*delta a 1*delta b 1
theorem actual_jet {L μ z:ℝ}(zp:0<z)(a b:I):
    HasDerivAt (fun t=>metric L μ t a b) (dRadial L μ z a b) z:=by
  unfold metric dRadial
  have A:=((hasDerivAt_const z (L^2)).fun_div (hasDerivAt_pow 2 z) (pow_ne_zero _ zp.ne')).mul_const (eta a b)
  have B:=((hasDerivAt_pow 2 z).const_mul (μ*L^2)).mul_const (delta a 1) |>.mul_const (delta b 1)
  apply (A.fun_add B).congr_deriv
  try simp only [Pi.pow_apply]
  field_simp [zp.ne'] <;>ring
def coordD (f:ℝ→ℝ)(z:ℝ)(a:I):ℝ:=
  if a=0 then deriv f z else deriv (fun _:ℝ=>f z) 0
theorem actual_partial {L μ z:ℝ}(zp:0<z)(k a b:I):
    coordD (fun t=>metric L μ t a b) z k=delta k 0*dRadial L μ z a b:=by
  unfold coordD delta
  split_ifs <;>simp [(actual_jet zp a b).deriv]
def actualConnection (L μ z:ℝ)(k a b:I):ℝ:=
  (∑j:I,inverse L μ z k j*
    (coordD (fun t=>metric L μ t j b) z a+
      coordD (fun t=>metric L μ t j a) z b-
      coordD (fun t=>metric L μ t a b) z j))/2
def coeff (μ z:ℝ)(k a b:I):ℝ:=
   -(delta k b*delta a 0+delta k a*delta b 0-eta a b*delta k 0)/z
   -μ*z^3*delta k 0*delta a 1*delta b 1
   -2*μ*z^3*delta k 2*(delta a 0*delta b 1+delta b 0*delta a 1)
theorem actual_connection {L μ z:ℝ}(lp:0<L)(zp:0<z)(k a b:I):
    actualConnection L μ z k a b=coeff μ z k a b:=by
  unfold actualConnection
  simp_rw [actual_partial zp]
  fin_cases k <;>fin_cases a <;>fin_cases b <;>
    norm_num [Fin.sum_univ_succ,inverse,dRadial,coeff,delta,eta] <;>
    field_simp [lp.ne',zp.ne'] <;>ring
#print axioms actual_inverse
#print axioms actual_jet
#print axioms actual_connection
end AdS5CFT4.Gauge.NullWave

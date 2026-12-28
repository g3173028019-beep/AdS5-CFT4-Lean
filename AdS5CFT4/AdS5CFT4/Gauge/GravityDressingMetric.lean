import AdS5CFT4.Protected.PBHMetric
import Mathlib.Tactic

/-! Linearized finite-cutoff gravitational radial dressing in actual
Poincare AdS5. Reuse the earlier PBH FG metric, warp derivative and
coordinate shifts (mathematics only). The present Lie variation is
of an arbitrary vector, not assumed FG-preserving. Boundary coordinates
are (t,x1,x2,x3), η=diag(-1,1,1,1), radial z>0.
The dimensionless perturbation is h=(z/L)² δg.
Giddings–Kinsella arXiv:1802.01602; gravitational line/axial dressing.
-/
noncomputable section
namespace AdS5CFT4.Gauge.GravityDressing
open Real Matrix Set Filter Finset
open AdS5CFT4.Protected.PBH (B X I radial tang LocalFG shift Dx coordPartial warp warp_jet bulkMetric)
open scoped BigOperators Topology

def sign (i:B):ℝ:=if i=0 then -1 else 1
def eta:Matrix B B ℝ:=Matrix.diagonal sign

theorem eta_inv:eta*eta=1:=by
  rw [eta,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  by_cases h:i=0 <;>simp [sign,h]

theorem eta_symm (i j:B):eta i j=eta j i:=by
  by_cases h:i=j
  · simp [h]
  · simp [eta,Matrix.diagonal_apply,h,Ne.symm h]

def flatFG:LocalFG where
  g:=fun _ _=>eta
  inv:=fun _ _=>eta
  symmetric:=fun _ _=>eta_symm
  inverse:=fun _ _=>eta_inv
  inverse_symmetric:=fun _ _=>eta_symm
  inverse_radial_cont:=fun _ _ _=>continuous_const
  radial_diff:=fun _ _ _ _=>differentiableAt_const _
  spatial_diff:=fun _ _ _ _ _=>differentiableAt_const _
  sigma:=fun _=>0
  sigma_diff:=fun _ _=>differentiableAt_const _

abbrev Field:=ℝ→X→I→ℝ
abbrev Last:=ℝ→X→I→I→ℝ
def G (L z:ℝ)(x:X)(i j:I):ℝ:=bulkMetric flatFG L z x i j

def lie (ξ:Field)(L z:ℝ)(x:X)(i j:I):ℝ:=
  ∑k:I,(ξ z x k*coordPartial (fun r y=>G L r y i j) z x k+
      G L z x k j*coordPartial (fun r y=>ξ r y k) z x i+
      G L z x i k*coordPartial (fun r y=>ξ r y k) z x j)

def normalizedLie (ξ:Field)(L z:ℝ)(x:X)(i j:I):ℝ:=lie ξ L z x i j/warp L z
def ξR (ξ:Field)(z:ℝ)(x:X):ℝ:=ξ z x radial
def ξTlower (ξ:Field)(z:ℝ)(x:X)(i:B):ℝ:=sign i*ξ z x (tang i)

theorem actual_lie_rr (ξ:Field){L z:ℝ}(hL:0<L)(hz:0<z)(x:X):
    normalizedLie ξ L z x radial radial=2*deriv (fun r=>ξR ξ r x) z-2*ξR ξ z x/z:=by
  unfold normalizedLie lie ξR
  simp [G,Fintype.sum_sum_type,bulkMetric,flatFG,coordPartial,radial,tang,Dx,(warp_jet L z hz).deriv]
  unfold warp
  field_simp [hL.ne',hz.ne']
  ring

theorem actual_lie_rt (ξ:Field){L z:ℝ}(hL:0<L)(hz:0<z)(x:X)(i:B):
    normalizedLie ξ L z x radial (tang i)=
      sign i*deriv (fun r=>ξ r x (tang i)) z+Dx (ξR ξ z) x i:=by
  unfold normalizedLie lie ξR
  simp [G,Fintype.sum_sum_type,bulkMetric,flatFG,coordPartial,radial,tang,Dx,eta,
    Matrix.diagonal_apply]
  unfold warp
  field_simp [hL.ne',hz.ne']
  ring

theorem actual_lie_rt_lower (ξ:Field){L z:ℝ}(hL:0<L)(hz:0<z)(x:X)(i:B)
    (D:DifferentiableAt ℝ (fun r=>ξ r x (tang i)) z):
    normalizedLie ξ L z x radial (tang i)=
      deriv (fun r=>ξTlower ξ r x i) z+Dx (ξR ξ z) x i:=by
  rw [actual_lie_rt ξ hL hz]
  unfold ξTlower
  rw [((D.hasDerivAt).const_mul (sign i)).deriv]

#print axioms eta_inv
#print axioms actual_lie_rr
#print axioms actual_lie_rt_lower
end AdS5CFT4.Gauge.GravityDressing

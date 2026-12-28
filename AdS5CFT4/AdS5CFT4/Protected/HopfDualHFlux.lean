import AdS5CFT4.Protected.HopfBuscherAction
import AdS5CFT4.Protected.HopfCPFlux

/-! True H=dB on the local Buscher-dual product chart and its
nonzero quantized flux on CP¹×S¹. Coordinates tildeψ and ψ
both use 2π periods. Orientation B′=α A∧dtildeψ. The original
bundle has Chern number one, while the dual circle is a product
with a globally nontrivial B gauge field in the usual topological
T-duality setup; we compute its selected actual chart period. -/
noncomputable section
namespace AdS5CFT4.Protected.HopfT
open Real MeasureTheory Set

def Bvariation(α:ℝ)(u v z w:U)(ν ξ:ℝ):ℝ:=α*(connectionVariation u v z*ξ-connectionVariation u v w*ν)
lemma actual_B_deriv(α:ℝ)(u v z w:U)(ν ξ:ℝ):
    HasDerivAt (fun t:ℝ=>dualB α (u+t • v) z w ν ξ) (Bvariation α u v z w ν ξ) 0:=by
  unfold dualB Bvariation
  exact (((actual_connection_jet u v z).mul_const ξ).sub ((actual_connection_jet u v w).mul_const ν)).const_mul α

def dualH(α:ℝ)(u v z w:U)(ω ν ξ:ℝ):ℝ:=
    α*(curvature u v z*ξ+curvature u z w*ω+curvature u w v*ν)
theorem actual_dual_exterior_H(α:ℝ)(u v z w:U)(ω ν ξ:ℝ):
    deriv (fun t:ℝ=>dualB α (u+t • v) z w ν ξ) 0+
    deriv (fun t:ℝ=>dualB α (u+t • z) w v ξ ω) 0+
    deriv (fun t:ℝ=>dualB α (u+t • w) v z ω ν) 0=dualH α u v z w ω ν ξ:=by
  rw [(actual_B_deriv α u v z w ν ξ).deriv,(actual_B_deriv α u z w v ξ ω).deriv,(actual_B_deriv α u w v z ω ν).deriv]
  unfold Bvariation dualH curvature;ring
lemma cp1circleH(α r φ:ℝ):
    dualH α (cp1 r φ) (cp1Rad φ) (cp1Ang r φ) 0 0 0 1=α*capDensity r:=by
  unfold dualH;rw [cp1_true_curvature];unfold capDensity;ring

def dualHPeriod(α:ℝ):ℝ:=∫θ in (0:ℝ)..2*π,∫φ in (0:ℝ)..2*π,
    ∫r in Ioi (0:ℝ),dualH α (cp1 r φ) (cp1Rad φ) (cp1Ang r φ) 0 0 0 1
theorem actual_dual_H_period(α:ℝ):dualHPeriod α=(2*π)^2*α:=by
  unfold dualHPeriod
  simp_rw [cp1circleH,integral_const_mul,actual_radial_curvature_period,mul_one]
  simp;ring
theorem actual_dual_H_integer(α:ℝ)(hα:0<α):dualHPeriod α/((2*π)^2*α)=1:=by
  rw [actual_dual_H_period];field_simp [pi_ne_zero,hα.ne']

/-- Local radius relation from original/dual physical metric;
the dual radius becomes string-small when original sphere is
large. The dilaton Buscher prescription is a separate string
path-integral input, not derived by the classical Hessian. -/
def dualRadius(L α:ℝ):ℝ:=α/L
def dualCoupling(gs L α:ℝ):ℝ:=gs*sqrt α/L
theorem reciprocal_radius(L α:ℝ)(hL:0<L)(hα:0<α):L*dualRadius L α=α ∧
    dualRadius L α/sqrt α=sqrt α/L:=by
  unfold dualRadius;constructor
  · field_simp [hL.ne']
  · have H:=sq_sqrt hα.le
    field_simp [hL.ne',(sqrt_pos.mpr hα).ne'];linear_combination -H
lemma local_momentum_winding(L α:ℝ)(hL:0<L)(hα:0<α)(j w:ℤ):
    (j:ℝ)/L=(j:ℝ)*dualRadius L α/α ∧ (w:ℝ)*L/α=(w:ℝ)/dualRadius L α:=by
  unfold dualRadius;constructor <;> field_simp [hL.ne',hα.ne']
#print axioms actual_dual_exterior_H
#print axioms actual_dual_H_period
#print axioms actual_dual_H_integer
#print axioms reciprocal_radius
end AdS5CFT4.Protected.HopfT

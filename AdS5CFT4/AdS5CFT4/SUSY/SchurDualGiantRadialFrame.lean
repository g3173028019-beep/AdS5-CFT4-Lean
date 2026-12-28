import AdS5CFT4.SUSY.SchurGiantCenterFrame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! Actual global-AdS hyperbolic radial coframe for the dual giant.
Take a unit S3 normal frame at the angular point; its intrinsic
angular spin connection is separate and has no radial leg. Here
e^t=coshα dt, e^r=L dα, e^i=L sinhα ê^i. The Cartan
radial-warp terms are solved directly and have ω_α=0. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
def radialScale(L α:ℝ)(i:Fin 5):ℝ:=![cosh α,L*sinh α,L*sinh α,L*sinh α,L] i
def radialScaleD(L α:ℝ)(i:Fin 5):ℝ:=![sinh α,L*cosh α,L*cosh α,L*cosh α,0] i
def radialFrame(L α:ℝ)(a μ:Fin 5):ℝ:=radialScale L α a*de a μ
def radialFrameD(L α:ℝ)(ν a μ:Fin 5):ℝ:=de ν rid*radialScaleD L α a*de a μ
def radialOmega(L α:ℝ)(μ a b:Fin 5):ℝ:=
 (η a*radialScaleD L α a*de μ a*de b rid-
  η b*radialScaleD L α b*de μ b*de a rid)/L
def radialOmegaMixed(L α:ℝ)(μ a b:Fin 5):ℝ:=η a*radialOmega L α μ a b
lemma radialScale_deriv(L α:ℝ)(i:Fin 5):
 HasDerivAt (fun t:ℝ=>radialScale L t i) (radialScaleD L α i) α:=by
 fin_cases i
 · exact Real.hasDerivAt_cosh α
 · exact (Real.hasDerivAt_sinh α).const_mul L
 · exact (Real.hasDerivAt_sinh α).const_mul L
 · exact (Real.hasDerivAt_sinh α).const_mul L
 · exact hasDerivAt_const α L
theorem radialFrame_derivative(L α:ℝ)(a μ:Fin 5):
 HasDerivAt (fun t:ℝ=>radialFrame L t a μ) (radialFrameD L α rid a μ) α:=by
 unfold radialFrame radialFrameD
 rw [show de rid rid=1 from rfl,one_mul]
 exact (radialScale_deriv L α a).mul_const (de a μ)
theorem radialOmega_skew(L α:ℝ)(μ a b:Fin 5):
 radialOmega L α μ a b+radialOmega L α μ b a=0:=by unfold radialOmega;ring
theorem radialOmega_zero(L α:ℝ)(a b:Fin 5):radialOmega L α rid a b=0:=by
 fin_cases a<;>fin_cases b<;>norm_num [radialOmega,de,radialScaleD,η,rid]
/-- Verify all Cartan radial-warp coefficients. The genuine intrinsic
angular torsion is supplied independently by the S3 unit normal
coframe and is zero at the chosen angular point. -/
theorem radial_torsion{L:ℝ}(hL:0<L)(α:ℝ)(ν a μ:Fin 5):
 radialFrameD L α ν a μ-radialFrameD L α μ a ν+
 (∑b:Fin 5,(radialOmegaMixed L α ν a b*radialFrame L α b μ-
          radialOmegaMixed L α μ a b*radialFrame L α b ν))=0:=by
 fin_cases ν<;>fin_cases a<;>fin_cases μ<;>
 norm_num [radialFrameD,radialOmegaMixed,radialOmega,radialFrame,
  radialScale,radialScaleD,η,de,rid,Fin.sum_univ_succ] <;>
 field_simp [hL.ne'] <;>ring
/-- In the actual radial coframe, the inverse vielbein along α is
1/L and the spin connection leg α vanishes. -/
theorem radial_spin_conn_zero(L α:ℝ):
 (1/4:ℂ) • (∑a:Fin 5,∑b:Fin 5,(radialOmega L α rid a b:ℂ) • (ga a*ga b))=0:=by
 simp [radialOmega_zero]
theorem radial_proper_scale(L α:ℝ):radialFrame L α rid rid=L:=by norm_num [radialFrame,radialScale,de,rid]
#print axioms radialFrame_derivative
#print axioms radial_torsion
#print axioms radial_spin_conn_zero
end AdS5CFT4.SUSY.IIBSpin

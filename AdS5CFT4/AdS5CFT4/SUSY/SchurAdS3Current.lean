import AdS5CFT4.SUSY.SchurAdS3Level
import Mathlib.Analysis.Complex.CauchyIntegral
/-! Linearized Chern--Simons boundary flatness point-source readout.
For the holomorphic polarization, physical source A_bar couples as
(1/π)∫ A_bar J in real boundary coordinates. The contour flux of
1/[π(z−w)] fixes the point-source Green normalization, not an adjustable
constant. The response at separated points is its actual complex
derivative; the canonical boundary variation fixes the affine
two-point coefficient. Holomorphic test contour and separated response
are proved; general smooth distribution extensions/contact terms,
and the full nonlinear source solution, remain separate. -/
noncomputable section
namespace AdS5CFT4.SUSY.SchurBulk
open Real Complex Matrix Metric
open scoped Interval
def responseBoundary(a:ℂ):Fin 2→Col 2:=![a • flavorGenerator,0]
def sourceVariation(e:ℂ):Fin 2→Col 2:=![0,e • flavorGenerator]
def readCurrent(k a:ℂ):ℂ:= -k/2*a
/-- dz∧dbarz=-2i dx∧dy; the actual flavor trace is −1/2 and the
previous polarization is s=+1. The signed real-area source variation
therefore reads J=−k/2 A_z for a source pairing e J/π. -/
theorem actual_source_read(k a e:ℂ):
 ((-Complex.I*k/(4*(π:ℂ)))*bdyWedge (responseBoundary a) (sourceVariation e)+
  deriv (fun r:ℂ=>bdyMetric k 1 (responseBoundary a+r • sourceVariation e)) 0)*(-2*Complex.I)=
  e*readCurrent k a/(π:ℂ):=by
 rw [actual_boundary_polarization,(selected_hol (responseBoundary a)).1,(selected_hol (responseBoundary a)).2]
 have G:pair flavorGenerator flavorGenerator= -(1:ℂ)/2:=by
    unfold pair;rw [←fundamental_trace];exact actual_trace_ratio.1
 unfold pair at G
 simp [responseBoundary,sourceVariation,pair,readCurrent,G]
 ring_nf
 rw [Complex.I_sq] <;>ring
def potential(w z:ℂ):ℂ:=(π:ℂ)⁻¹*(z-w)⁻¹
def response(w z:ℂ):ℂ:= -(π:ℂ)⁻¹*(z-w)⁻¹^2
theorem actual_derivative {w z:ℂ}(H:z≠w):HasDerivAt (potential w) (response w z) z:=by
 have D:z-w≠0:=sub_ne_zero.mpr H
 unfold potential response
 convert (((hasDerivAt_id z).sub_const w).inv D).const_mul ((π:ℂ)⁻¹) using 1
 · rfl
 · simp <;>ring
theorem away_holomorphic {w z:ℂ}(H:z≠w):DifferentiableAt ℂ (potential w) z:=(actual_derivative H).differentiableAt
theorem point_flux(w:ℂ){R:ℝ}(H:0<R):
 (2*Complex.I)⁻¹*(∮ z in C(w,R),potential w z)=1:=by
 have hw:w∈ball w R:=mem_ball_self H
 unfold potential;rw [circleIntegral.integral_const_mul,circleIntegral.integral_sub_inv_of_mem_ball hw]
 field_simp [Complex.I_ne_zero,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]
/-- Holomorphic test evaluation; this is the actual contour point
source identity rather than a stipulated residue coefficient. -/
theorem test_flux(w:ℂ){R:ℝ}(H:0<R)(f:ℂ→ℂ)(F:DifferentiableOn ℂ f (closedBall w R)):
 (2*Complex.I)⁻¹*(∮ z in C(w,R),potential w z*f z)=f w:=by
 have hw:w∈ball w R:=mem_ball_self H
 have CF:=F.circleIntegral_sub_inv_smul hw
 unfold potential
 simp_rw [mul_assoc]
 rw [circleIntegral.integral_const_mul]
 change (2*Complex.I)⁻¹*((π:ℂ)⁻¹*(∮ z in C(w,R),(z-w)⁻¹ • f z))=_
 rw [CF];simp [smul_eq_mul]
 field_simp [Complex.I_ne_zero,show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>rw [Complex.I_sq] <;>ring
def separatedJJ(k w z:ℂ):ℂ:=(π:ℂ)*readCurrent k (deriv (potential w) z)
theorem actual_current_two_point(k:ℂ){w z:ℂ}(H:z≠w):
 separatedJJ k w z=(k/2)*(z-w)⁻¹^2:=by
 unfold separatedJJ readCurrent
 rw [(actual_derivative H).deriv];unfold response
 field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero] <;>ring
theorem bulk_and_boundary(k w z:ℂ)(D:z≠w):
 separatedJJ (k+1/2) w z-separatedJJ k w z=(1/4:ℂ)*(z-w)⁻¹^2:=by
 rw [actual_current_two_point _ D,actual_current_two_point _ D];ring
#print axioms actual_source_read
#print axioms point_flux
#print axioms test_flux
#print axioms actual_current_two_point
end AdS5CFT4.SUSY.SchurBulk

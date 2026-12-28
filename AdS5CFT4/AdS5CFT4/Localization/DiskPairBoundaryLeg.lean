import AdS5CFT4.Localization.DiskPairVertex
import AdS5CFT4.Protected.BFSourceResponse
/-! # Exact axial BF source on an entire genuine circular disk
The independent log-source-normalized propagator is used here, not just its
leading term. For a boundary point on the normal through the circle center
at separation d, the exact denominator z²+|x−y|²=R²+d² is constant over
the disk. The worldsheet area measure and minimal-disk metric weights were
computed independently. This gives the exact axial one-point profile,
the first far-radius descendant coefficient, and a direct check that the
intrinsic Hessian trace integrates to zero for this full nonconstant
normalizable source. This does not prove vanishing Hessian boundary flux
for all two-disk Green functions.
-/
open Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.DiskPairBoundaryLeg
open DiskPairKernel DiskPairFarLimit
open AdS5CFT4.Protected.Witten.BF
def axialDist(R z φ d:ℝ):ℝ:=(x R z φ)^2+(y R z φ)^2+d^2
theorem axial_denominator {R z:ℝ}(R0:0<R)(Z:z∈Ioo (0:ℝ) R)(φ d:ℝ):
    z^2+axialDist R z φ d=R^2+d^2:=by
  unfold axialDist x y
  have H:=radius_sq R0 Z
  linear_combination H+(radius R z)^2*(sin_sq_add_cos_sq φ)
def areaLeg(R d:ℝ)(p:Coord):ℝ:=R/p.1^2*propagator p.1 (axialDist R p.1 p.2 d)
theorem leg_constant {R:ℝ}(R0:0<R)(d:ℝ){p:Coord}(P:p∈region R):
    areaLeg R d p=R/(2*π^2*(R^2+d^2)^2):=by
  have H:=axial_denominator R0 P.1 p.2 d
  unfold areaLeg propagator
  rw [H]
  field_simp [P.1.1.ne',pi_ne_zero,show R^2+d^2≠0 by positivity] <;>ring
def axialIntegral(R d:ℝ):ℝ:=∫p,areaLeg R d p ∂coord R
theorem exact_axial {R:ℝ}(R0:0<R)(d:ℝ):
    axialIntegral R d=R^2/(π*(R^2+d^2)^2):=by
  have E:axialIntegral R d=∫p,R/(2*π^2*(R^2+d^2)^2) ∂coord R:=by
    unfold axialIntegral
    apply integral_congr_ae
    filter_upwards [coord_mem R] with p P
    exact leg_constant R0 d P
  rw [E,integral_const,smul_eq_mul,coord_mass R0.le]
  field_simp [pi_ne_zero,show R^2+d^2≠0 by positivity] <;>ring
def rescaledAxial(R e:ℝ):ℝ:=R^2/(π*(1+R^2*e)^2)
theorem rescaled_exact {R e:ℝ}(R0:0<R)(E:0<e):
    axialIntegral R (1/sqrt e)/e^2=rescaledAxial R e:=by
  rw [exact_axial R0]
  unfold rescaledAxial
  rw [div_pow,one_pow,sq_sqrt E.le]
  field_simp [pi_ne_zero,E.ne',show 1+R^2*e≠0 by positivity,
    show R^2+1/e≠0 by positivity] <;>ring
theorem descendant(R:ℝ):
    HasDerivAt (rescaledAxial R) (-2*R^4/π) 0:=by
  have H:=((hasDerivAt_id' (0:ℝ)).const_mul (R^2)).const_add 1
  have K:HasDerivAt (fun e:ℝ ↦(1+R^2*e)^2) (2*R^2) 0:=by
    apply (H.pow 2).congr_deriv
    norm_num
  have J:HasDerivAt (fun e:ℝ ↦π*(1+R^2*e)^2) (π*(2*R^2)) 0:=K.const_mul π
  have Q:π*(1+R^2*(0:ℝ))^2≠0:=by simpa using pi_ne_zero
  apply ((hasDerivAt_const (0:ℝ) (R^2)).div J Q).congr_deriv
  norm_num
  field_simp [pi_ne_zero] <;>ring
-- The axial leg is exactly z² times a constant across the entire disk.
def axialScalar(R d z:ℝ):ℝ:=z^2/(2*π^2*(R^2+d^2)^2)
def radialFlux(R d z:ℝ):ℝ:=DiskPairVertex.fluxZ R z*deriv (axialScalar R d) z
theorem axial_derivative(R d z:ℝ):
    HasDerivAt (axialScalar R d) (2*z/(2*π^2*(R^2+d^2)^2)) z:=by
  apply ((hasDerivAt_pow 2 z).div_const (2*π^2*(R^2+d^2)^2)).congr_deriv
  norm_num
theorem flux_exact(R d z:ℝ):
    radialFlux R d z=(R^2-z^2)/R*(2*z/(2*π^2*(R^2+d^2)^2)):=by
  rw [radialFlux,(axial_derivative R d z).deriv]
  rfl
theorem flux_endpoints(R d:ℝ):radialFlux R d 0=0 ∧ radialFlux R d R=0:=by
  rw [flux_exact,flux_exact]
  constructor <;> ring
def laplaceDensity(R d z:ℝ):ℝ:=(2*R^2-6*z^2)/(R*(2*π^2*(R^2+d^2)^2))
theorem flux_derivative {R:ℝ}(R0:0<R)(d z:ℝ):HasDerivAt (radialFlux R d) (laplaceDensity R d z) z:=by
  have H:=(((hasDerivAt_pow 2 z).const_sub (R^2)).div_const R).mul
    (((hasDerivAt_id' z).const_mul 2).div_const (2*π^2*(R^2+d^2)^2))
  have E:radialFlux R d=(fun z ↦(R^2-z^2)/R*(2*z/(2*π^2*(R^2+d^2)^2))):=funext (flux_exact R d)
  rw [E]
  apply H.congr_deriv
  unfold laplaceDensity
  norm_num
  field_simp [R0.ne',pi_ne_zero,show R^2+d^2≠0 by positivity] <;>ring
theorem laplace_zero {R:ℝ}(R0:0<R)(d:ℝ):
    (∫z in (0:ℝ)..R,laplaceDensity R d z)=0:=by
  have C:Continuous (laplaceDensity R d):=by unfold laplaceDensity;fun_prop
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le R0.le
    (fun z _ ↦(flux_derivative R0 d z).continuousAt.continuousWithinAt)
    (fun z _ ↦flux_derivative R0 d z) (C.intervalIntegrable _ _)
  rw [(flux_endpoints R d).1,(flux_endpoints R d).2,sub_self] at H
  exact H
#print axioms exact_axial
#print axioms descendant
#print axioms laplace_zero
end AdS5CFT4.Localization.DiskPairBoundaryLeg

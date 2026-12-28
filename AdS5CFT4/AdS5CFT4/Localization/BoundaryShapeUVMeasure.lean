import AdS5CFT4.Localization.BoundaryShapeUVProduct
import AdS5CFT4.Localization.BoundaryNeumannDisplacement
/-! Actual reference round-S⁵ measure for the SO(3)×SO(3)-invariant
UV coefficient. The geometric formula from the two round S² factors
is the measure 16/π sin²θ cos²θ dθ. Compute its two required integrals
rather than imposing the angular cancellation. The ten-dimensional
gauge/reduction through order r^-4 and holographic extraction map
(Waddell 7.59, 7.73, 7.76; B.36) are explicit physical inputs. -/
noncomputable section
open Real MeasureTheory intervalIntegral Set
namespace AdS5CFT4.Localization.BoundaryShape

def sphereWeight(θ:ℝ):ℝ:=(sin θ)^2*(cos θ)^2
-- Parenthesized form avoids interpreting sin(theta^2).
theorem weight_exact(θ:ℝ):sphereWeight θ=(sin θ)^2*(cos θ)^2:=rfl

def avgCoeff(f:ℝ→ℝ):ℝ:=16/π*∫θ in (0:ℝ)..π/2,sphereWeight θ*f θ

theorem weight_D(θ:ℝ):HasDerivAt (fun θ:ℝ↦θ/8-sin (4*θ)/32) (sphereWeight θ) θ:=by
  apply (((hasDerivAt_id' θ).div_const 8).sub (((hasDerivAt_sin (4*θ)).comp θ ((hasDerivAt_id' θ).const_mul 4)).div_const 32)).congr_deriv
  simp
  rw [weight_exact,show 4*θ=2*(2*θ) by ring,cos_two_mul,cos_two_mul]
  linear_combination -(cos θ)^2*(sin_sq_add_cos_sq θ)
theorem weight_integral:(∫θ in (0:ℝ)..π/2,sphereWeight θ)=π/16:=by
  have C:Continuous sphereWeight:=by unfold sphereWeight;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _↦weight_D θ) (C.intervalIntegrable _ _)]
  rw [show 4*(π/2)=2*π by ring,sin_two_pi]
  simp;ring

theorem Y2_cos(θ:ℝ):Y2 (cos θ)=cos (2*θ):=by rw [cos_two_mul];rfl
theorem weightY_D(θ:ℝ):
    HasDerivAt (fun θ:ℝ↦(sin (2*θ))^3/24) (sphereWeight θ*Y2 (cos θ)) θ:=by
  apply ((((hasDerivAt_sin (2*θ)).comp θ ((hasDerivAt_id' θ).const_mul 2)).pow 3).div_const 24).congr_deriv
  simp only [Function.comp_apply]
  rw [weight_exact,Y2_cos,sin_two_mul]
  norm_num;ring
theorem weightY_integral:(∫θ in (0:ℝ)..π/2,sphereWeight θ*Y2 (cos θ))=0:=by
  have C:Continuous (fun θ:ℝ↦sphereWeight θ*Y2 (cos θ)):=by unfold sphereWeight Y2;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _↦weightY_D θ) (C.intervalIntegrable _ _)]
  rw [show 2*(π/2)=π by ring,sin_pi];simp

theorem angular_mean(a b:ℝ):
    avgCoeff (fun θ↦a+b*Y2 (cos θ))=a:=by
  unfold avgCoeff
  have E:(fun θ↦sphereWeight θ*(a+b*Y2 (cos θ)))=
      fun θ↦a*sphereWeight θ+b*(sphereWeight θ*Y2 (cos θ)):=by funext θ;ring
  rw [E]
  have C:Continuous (fun θ:ℝ↦a*sphereWeight θ):=by unfold sphereWeight;fun_prop
  have D:Continuous (fun θ:ℝ↦b*(sphereWeight θ*Y2 (cos θ))):=by unfold sphereWeight Y2;fun_prop
  rw [intervalIntegral.integral_add (C.intervalIntegrable _ _) (D.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,weight_integral,weightY_integral]
  field_simp [pi_ne_zero] <;> ring

def avgUV(a b l k gauge:ℝ):ℝ:=avgCoeff (fun θ↦(a+b)^2-Mcoef a b l k (cos θ)+gauge*Y2 (cos θ))
theorem avgUV_exact(a b l k gauge:ℝ):
    avgUV a b l k gauge=(a+b)^2-a*b+(a*l^2+b*k^2)/3:=by
  unfold avgUV Mcoef
  have E:(fun θ↦(a+b)^2-(a*b-(a*l^2+b*k^2)/3+2/3*(a*l^2-b*k^2)*Y2 (cos θ))+gauge*Y2 (cos θ))=
      fun θ↦(a+b)^2-a*b+(a*l^2+b*k^2)/3+(gauge-2/3*(a*l^2-b*k^2))*Y2 (cos θ):=by
    funext θ;ring
  rw [E,angular_mean]

/-- This is the supplied KK/FG map applied to the measured coefficient,
not an independent proof of ten-dimensional nonlinear KK reduction. -/
def fgP4(a b l k gauge:ℝ):ℝ:=avgUV a b l k gauge/(16*((a+b)/2)^2)
def cdIIB(a b l k gauge:ℝ):ℝ:=120*((a+b)/2)^2/π^2*(fgP4 a b l k gauge-1/8)
theorem cd_extract{a b:ℝ}(H:a+b≠0)(l k gauge:ℝ):
    cdIIB a b l k gauge=
      15/π^4*((π*a/2)^2+(π*b/2)^2)+5/π^3*(π*a/2*l^2+π*b/2*k^2):=by
  unfold cdIIB fgP4
  rw [avgUV_exact]
  field_simp [H,pi_ne_zero]
  ring

theorem physical_cd{nD nNS g l k:ℝ}(H:nD+nNS≠0):
    cdIIB (2*nD/π) (2*nNS/π) l k g=
      15/π^4*(nD^2+nNS^2)+5/π^3*(nD*l^2+nNS*k^2):=by
  have S:2*nD/π+2*nNS/π≠0:=by
    rw [←add_div,←mul_add];exact div_ne_zero (mul_ne_zero (by norm_num) H) pi_ne_zero
  rw [cd_extract S]
  field_simp [pi_ne_zero] <;> ring

#print axioms angular_mean
#print axioms avgUV_exact
#print axioms physical_cd
end AdS5CFT4.Localization.BoundaryShape

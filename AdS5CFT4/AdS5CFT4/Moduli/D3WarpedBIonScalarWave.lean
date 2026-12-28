import AdS5CFT4.Moduli.D3WarpedBIonScalarDet
import AdS5CFT4.Moduli.D3BIonTransverseWave
/-! Actual spherical coordinate contraction and angular integral
of the warped, selected orthogonal scalar s-wave. Its quadratic
coefficient follows from the previously checked varying-warp
determinant. Derive the local test-variation wave residual. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BIon.WarpedSpectator
open Real Matrix Filter Set MeasureTheory
open scoped Matrix Topology Interval

def angularFrame(r θ:ℝ):Mat:=diagonal ![1,1,r,r*sin θ]
def rwVec(wt wr:ℝ):Vec:=![wt,wr,0,0]

def originalSphere(h p r θ ε wt wr:ℝ):Mat:=
    let a:=(sqrt h)⁻¹
    !![-a,p,0,0;-p,a+sqrt h*p^2,0,0;0,0,a*r^2,0;0,0,0,a*r^2*sin θ^2]+
      (sqrt h*ε^2) • Matrix.vecMulVec (rwVec wt wr) (rwVec wt wr)

theorem actual_sphere_pullback(h p r θ ε wt wr:ℝ):
    originalSphere h p r θ ε wt wr=
      angularFrame r θ*original h p ε (rwVec wt wr)*angularFrame r θ:=by
  ext i j
  simp only [angularFrame,Matrix.mul_diagonal,Matrix.diagonal_mul,originalSphere,original,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  fin_cases i <;>fin_cases j <;>norm_num [rwVec] <;>ring

theorem actual_sphere_det(h p r θ ε wt wr:ℝ):
    -(originalSphere h p r θ ε wt wr).det=(r^2*sin θ)^2*(-(original h p ε (rwVec wt wr)).det):=by
  have D:(angularFrame r θ).det=r^2*sin θ:=by
    rw [angularFrame,Matrix.det_diagonal];norm_num [Fin.prod_univ_succ];ring
  rw [actual_sphere_pullback,Matrix.det_mul,Matrix.det_mul,D]
  ring

def sphereLag(T h p r θ ε wt wr:ℝ):ℝ:=T*(r^2*sin θ/h-sqrt (-(originalSphere h p r θ ε wt wr).det))

theorem actual_sphere_lag {θ:ℝ}(hθ:θ∈Icc 0 π)(T h p r ε wt wr:ℝ):
    sphereLag T h p r θ ε wt wr=r^2*sin θ*lag T h p ε (rwVec wt wr):=by
  have P:0≤r^2*sin θ:=mul_nonneg (sq_nonneg _) (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  unfold sphereLag lag
  rw [actual_sphere_det,sqrt_mul (sq_nonneg _),sqrt_sq P]
  ring

def integratedLag(T h p r ε wt wr:ℝ):ℝ:=
    ∫φ in (0:ℝ)..2*π,∫θ in (0:ℝ)..π,sphereLag T h p r θ ε wt wr

theorem actual_angular_lag(T h p r ε wt wr:ℝ):
    integratedLag T h p r ε wt wr=4*π*r^2*lag T h p ε (rwVec wt wr):=by
  unfold integratedLag
  rw [←measuredFlux_actual r (lag T h p ε (rwVec wt wr))]
  unfold measuredFlux
  apply intervalIntegral.integral_congr
  intro φ _
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le pi_pos.le] at hθ
  exact actual_sphere_lag hθ T h p r ε wt wr

def radialQuadratic(T h p r wt wr:ℝ):ℝ:=2*π*T*r^2*((1+h*p^2)*wt^2-wr^2)

theorem measured_warped_quadratic(T p r wt wr:ℝ)(h:ℝ→ℝ)(hc:ContinuousAt h 0)(hp:0<h 0):
    Tendsto (fun ε=>(integratedLag T (h ε) p r ε wt wr-integratedLag T (h 0) p r 0 wt wr)/ε^2)
      (𝓝[≠] 0) (𝓝 (radialQuadratic T (h 0) p r wt wr)):=by
  have L:=(actual_changing_warp_quadratic T p (rwVec wt wr) h hc hp).const_mul (4*π*r^2)
  have E:4*π*r^2*(-T*quad (h 0) p (rwVec wt wr)/2)=radialQuadratic T (h 0) p r wt wr:=by
    norm_num [quad,rwVec,radialQuadratic];ring
  rw [E] at L
  apply L.congr'
  filter_upwards [] with ε
  rw [actual_angular_lag,actual_angular_lag]
  ring

theorem mode_variation_jet(T h p r ω f fp v vp:ℝ):
    HasDerivAt (fun ε=>radialQuadratic T h p r (ω*(f+ε*v)) (fp+ε*vp))
      (4*π*T*r^2*((1+h*p^2)*ω^2*f*v-fp*vp)) 0:=by
  have A:=((((hasDerivAt_id' (0:ℝ)).mul_const v).const_add f).const_mul ω).pow 2
  have B:=(((hasDerivAt_id' (0:ℝ)).mul_const vp).const_add fp).pow 2
  unfold radialQuadratic
  apply (((A.const_mul (1+h*p^2)).sub B).const_mul (2*π*T*r^2)).congr_deriv
  ring

theorem actual_warped_radial_variation {r:ℝ}(rp:0<r)(T h p ω:ℝ)(f fp v:ℝ→ℝ)(fpp:ℝ)
    (f1:HasDerivAt f (fp r) r)(f2:HasDerivAt fp fpp r)
    (test:HasDerivAt v (deriv v r) r):
    deriv (fun ε=>radialQuadratic T h p r (ω*(f r+ε*v r)) (fp r+ε*deriv v r)) 0=
      4*π*T*((r^2*(1+h*p^2)*ω^2*f r+2*r*fp r+r^2*fpp)*v r-
        deriv (fun s=>s^2*fp s*v s) r):=by
  rw [(mode_variation_jet T h p r ω (f r) (fp r) (v r) (deriv v r)).deriv,
    (Transverse.radialMode_Euler rp T 0 ω f fp v fpp f1 f2 test).deriv]
  ring

#print axioms actual_sphere_pullback
#print axioms actual_angular_lag
#print axioms measured_warped_quadratic
#print axioms actual_warped_radial_variation
end AdS5CFT4.Moduli.D3BIon.WarpedSpectator

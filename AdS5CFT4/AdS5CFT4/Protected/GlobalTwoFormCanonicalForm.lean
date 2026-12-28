import AdS5CFT4.Protected.GlobalTwoFormSpatialNorm
/-! Actual time-kinetic density on the selected two-real-dimensional
constrained solution family. The signed wedge from the original
Lorentzian inverse metric combines with the negative branch action
sign. Their product fixes a positive canonical symplectic form. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Complex MeasureTheory
open scoped Interval ComplexConjugate
open AdS5CFT4.Protected.GiantFluct (S3 s3Area)

def canonicalCoeff(K:ℝ)(m:ℕ):ℝ:= -K*integratedWedge m
lemma canonicalCoeff_read(K:ℝ)(m:ℕ):
 canonicalCoeff K m=2*K*Real.pi^2/(((m:ℝ)+1)*((m:ℝ)+2)):=by
 rw [canonicalCoeff,true_space_wedge_integral]
 ring
theorem canonicalCoeff_positive(K:ℝ)(K0:0<K)(m:ℕ):0<canonicalCoeff K m:=by
 rw [canonicalCoeff_read];positivity [Real.pi_pos]

lemma wedge_real(m:ℕ)(r:ℝ):2*smoothG m r*hp m r=wedgeDensity m r:=by
 unfold wedgeDensity smoothG hp
 rw [show 2*m+1=(m+1)+m by omega,pow_add]
 ring

def kineticDensity(m:ℕ)(r K x y vx vy:ℝ):ℝ:=
 -K*(x*vy-y*vx)*wedgeDensity m r

theorem original_time_density(m:ℕ)(r K x y vx vy:ℝ)
 (A:0<r)(B:r<Real.pi/2)(f:ℂ):
 let w:ℂ:=⟨x,y⟩
 let dw:ℂ:=⟨vx,vy⟩
 ((-(K:ℂ)*(globalPair (aScale r) (bScale r)
   (two f (coeffG m r*w) (coeffH m r*w))
   (timeMass (aScale r) (bScale r) (coeffG m r*dw) (coeffH m r*dw))+
   globalPair (aScale r) (bScale r)
    (timeMass (aScale r) (bScale r) (coeffG m r*dw) (coeffH m r*dw))
    (two f (coeffG m r*w) (coeffH m r*w))))/2).re=
 kineticDensity m r K x y vx vy:=by
 dsimp
 rw [original_g_read,coeffH,negative_branch_amplitude _ _ K (smoothG m r) (hp m r)
   (a_positive r A B) (b_positive r A B)]
 unfold kineticDensity
 rw [←wedge_real]
 simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
   Complex.conj_re,Complex.conj_im]
 ring

/-- The continuous extension of the physical chart interior density;
the endpoints are null for radial Lebesgue integration. -/
def reducedKinetic(K:ℝ)(m:ℕ)(x y vx vy:ℝ):ℝ:=
 ∫r in (0:ℝ)..(Real.pi/2),∫_:S3,kineticDensity m r K x y vx vy ∂s3Area

theorem reduced_kinetic_read(K:ℝ)(m:ℕ)(x y vx vy:ℝ):
 reducedKinetic K m x y vx vy=canonicalCoeff K m*(x*vy-y*vx):=by
 unfold reducedKinetic kineticDensity canonicalCoeff integratedWedge
 simp_rw [integral_const_mul,intervalIntegral.integral_const_mul]
 ring

def thetaX(K:ℝ)(m:ℕ)(x y:ℝ):ℝ:=
 deriv (fun vx=>reducedKinetic K m x y vx 0) 0
def thetaY(K:ℝ)(m:ℕ)(x y:ℝ):ℝ:=
 deriv (fun vy=>reducedKinetic K m x y 0 vy) 0
lemma thetaX_read(K:ℝ)(m:ℕ)(x y:ℝ):thetaX K m x y= -(canonicalCoeff K m)*y:=by
 unfold thetaX
 have E:(fun vx:ℝ=>reducedKinetic K m x y vx 0)=fun vx=> (-(canonicalCoeff K m)*y)*vx:=by
   funext v;rw [reduced_kinetic_read];ring
 rw [E]
 simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (-(canonicalCoeff K m)*y)).deriv
lemma thetaY_read(K:ℝ)(m:ℕ)(x y:ℝ):thetaY K m x y=canonicalCoeff K m*x:=by
 unfold thetaY
 have E:(fun vy:ℝ=>reducedKinetic K m x y 0 vy)=fun vy=> (canonicalCoeff K m*x)*vy:=by
   funext v;rw [reduced_kinetic_read];ring
 rw [E]
 simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (canonicalCoeff K m*x)).deriv

theorem actual_canonical_curvature(K:ℝ)(m:ℕ)(x y:ℝ):
 deriv (fun x=>thetaY K m x y) x-deriv (fun y=>thetaX K m x y) y=2*canonicalCoeff K m:=by
 simp_rw [thetaY_read,thetaX_read]
 rw [((hasDerivAt_id' x).const_mul (canonicalCoeff K m)).deriv,
   ((hasDerivAt_id' y).const_mul (-(canonicalCoeff K m))).deriv]
 ring

#print axioms original_time_density
#print axioms reduced_kinetic_read
#print axioms actual_canonical_curvature
end AdS5CFT4.Protected.GlobalTwoForm

import AdS5CFT4.Moduli.CoulombShearScalarColor
import AdS5CFT4.Gauge.ColliderKinematics
/-! Standard tree Gaussian source readout of the original canonical
complex massive scalar stress. The improvement term is the actual
mixed derivative of the pair field; both spatial total momentum
components vanish in the two-particle rest frame. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open AdS5CFT4.Gauge.Collider Real
open Complex (I I_sq)

def restMomentum(m k θ φ:ℝ)(sign:ℝ):Four→ℝ:=
 ![-sqrt (m^2+k^2),sign*k*sin θ*cos φ,sign*k*sin θ*sin φ,sign*k*cos θ]

theorem true_mass_shell(m k θ φ:ℝ){σ:ℝ}(S:σ^2=1):
 (∑μ:Four,η μ*(restMomentum m k θ φ σ μ)^2)= -m^2:=by
 simp [restMomentum,η,Fin.sum_univ_four,mul_pow,S,sq_sqrt (by positivity:0≤m^2+k^2)]
 nlinarith [sin_sq_add_cos_sq θ,sin_sq_add_cos_sq φ,
    congrArg (fun x:ℝ=>k^2*sin θ^2*x) (sin_sq_add_cos_sq φ),
    congrArg (fun x:ℝ=>k^2*x) (sin_sq_add_cos_sq θ)]

def spatialProduct (p q:Four→ℝ)(x y:ℝ):ℂ:=
 (rayMode p 1 x*rayMode q 1 x)*(rayMode p 2 y*rayMode q 2 y)

def mixedImprovement(p q:Four→ℝ):ℂ:=
 deriv (fun x:ℝ=>deriv (spatialProduct p q x) 0) 0

theorem actual_mixed_improvement(p q:Four→ℝ):
 mixedImprovement p q= -((p 1:ℂ)+q 1)*((p 2:ℂ)+q 2):=by
 have A:HasDerivAt (fun y=>rayMode p 2 y*rayMode q 2 y)
    (I*((p 2:ℂ)+q 2)) 0:=by
  have T:=(rayMode_jet p 2).mul (rayMode_jet q 2)
  convert T using 1
  simp [rayMode]
  ring
 have B:HasDerivAt (fun x=>rayMode p 1 x*rayMode q 1 x)
    (I*((p 1:ℂ)+q 1)) 0:=by
  have T:=(rayMode_jet p 1).mul (rayMode_jet q 1)
  convert T using 1
  simp [rayMode]
  ring
 have C (x:ℝ):deriv (spatialProduct p q x) 0=
    (rayMode p 1 x*rayMode q 1 x)*(I*((p 2:ℂ)+q 2)):=by
  exact (A.const_mul _).deriv
 unfold mixedImprovement
 simp_rw [C]
 rw [(B.mul_const _).deriv]
 ring_nf
 simp [I_sq] <;> ring

/-- W and anti-W are distinct, so no identical-particle divisor. The
two spatial-gradient terms both arise from the complex scalar
original trace; coefficient 1/3 on its |W|² mixed derivative follows
from two canonical real scalars each with conformal 1/6. -/
def shearAmp(p q:Four→ℝ):ℂ:=
 rayDerivative p 1*rayDerivative q 2+rayDerivative p 2*rayDerivative q 1-
 (1/3:ℂ)*mixedImprovement p q

theorem actual_shear_amp(m k θ φ:ℝ):
 shearAmp (restMomentum m k θ φ 1) (restMomentum m k θ φ (-1))=
   (2*k^2*sin θ^2*cos φ*sin φ:ℝ):=by
 rw [shearAmp,rayDerivative_value,rayDerivative_value,rayDerivative_value,rayDerivative_value,
    actual_mixed_improvement]
 simp [restMomentum]
 push_cast
 ring_nf
 simp [I_sq] <;> ring

theorem actual_shear_intensity(m k θ φ:ℝ):
 Complex.normSq (shearAmp (restMomentum m k θ φ 1) (restMomentum m k θ φ (-1)))=
   4*k^4*sin θ^4*cos φ^2*sin φ^2:=by
 rw [actual_shear_amp,Complex.normSq_ofReal]
 ring

#print axioms true_mass_shell
#print axioms actual_mixed_improvement
#print axioms actual_shear_amp
#print axioms actual_shear_intensity
end AdS5CFT4.Moduli.CoulombShear

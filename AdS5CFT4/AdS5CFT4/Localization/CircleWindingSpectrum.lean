import AdS5CFT4.Localization.CircleMTheoryRadius
import AdS5CFT4.Moduli.RootSpectrum
/-! # Literal periodic off-diagonal Kaluza–Klein modes and winding mass
For commuting diagonal expectation values, use a genuine periodic
complex mode and its first covariant derivative in the color-root
sector of the circle. The actual second derivative gives the
momentum mass and the previous Hessian gives the transverse scalar
mass from the six independent noncompact differences. Independently
the stretched F1 with winding n in the T-dual transverse circle has
a covering-space Euclidean length: using x=2πα'X and the supplied
T-dual radius and F1 tension yields the identical mass, mode by mode.
Integer large gauge shifts relabel the tower. No full quantum
non-Abelian compactification or strong coupling extrapolation.
-/
noncomputable section
open Real Complex Matrix
namespace AdS5CFT4.Localization.CircleWindingSpectrum
open CircleWilsonHolonomy CircleMTheoryRadius Moduli

def mode(R:ℝ)(n:ℤ)(v:ℂ)(t:ℝ):ℂ:=gauge (circumference R) n t*v
def momentum(R a:ℝ)(n:ℤ):ℝ:=n/R+a
def cov(a:ℝ)(f:ℝ→ℂ)(t:ℝ):ℂ:=deriv f t+Complex.I*(a:ℂ)*f t
theorem geometric_shift{R:ℝ}(R0:0<R)(n:ℤ):
    shift (circumference R) n=n/R:=by
  unfold shift circumference
  field_simp [R0.ne',Real.pi_ne_zero]
theorem actual_periodic_mode{R:ℝ}(R0:0<R)(n:ℤ)(v:ℂ):
    Function.Periodic (mode R n v) (circumference R):=by
  intro t
  unfold mode
  rw [actual_periodic (show 0<circumference R by unfold circumference;positivity) n t]
theorem literal_mode_derivative{R:ℝ}(R0:0<R)(n:ℤ)(v:ℂ)(t:ℝ):
    HasDerivAt (mode R n v) (Complex.I*((n:ℝ)/R:ℂ)*mode R n v t) t:=by
  unfold mode
  have D:=(actual_gauge_derivative (circumference R) n t).mul_const v
  rw [geometric_shift R0] at D
  simpa only [mul_assoc,Complex.ofReal_div] using D
theorem actual_cov{R:ℝ}(R0:0<R)(a:ℝ)(n:ℤ)(v:ℂ)(t:ℝ):
    cov a (mode R n v) t=Complex.I*(momentum R a n:ℂ)*mode R n v t:=by
  unfold cov momentum
  rw [(literal_mode_derivative R0 n v t).deriv]
  push_cast;ring
theorem cov_mode{R:ℝ}(R0:0<R)(a:ℝ)(n:ℤ)(v:ℂ):
    cov a (mode R n v)=mode R n (Complex.I*(momentum R a n:ℂ)*v):=by
  funext t;rw [actual_cov R0];unfold mode;ring
theorem actual_second_cov{R:ℝ}(R0:0<R)(a:ℝ)(n:ℤ)(v:ℂ)(t:ℝ):
    -cov a (cov a (mode R n v)) t=(momentum R a n:ℂ)^2*mode R n v t:=by
  rw [cov_mode R0,actual_cov R0]
  unfold mode
  linear_combination -(momentum R a n:ℂ)^2*gauge (circumference R) n t*v*(Complex.I_mul_I)

def kineticRoot(R a:ℝ)(n:ℤ)(d:RealSix)(v:ComplexSix)(t:ℝ):ComplexSix:=fun i↦
  rootMass d (fun j↦mode R n (v j) t) i-cov a (cov a (mode R n (v i))) t
def rootKKsq(R a:ℝ)(n:ℤ)(d:RealSix):ℝ:=massSq d+momentum R a n^2
theorem transverse_mode{R:ℝ}(R0:0<R)(a:ℝ)(n:ℤ)(d:RealSix)(v:ComplexSix)
    (V:longitudinal d v=0)(t:ℝ):
    kineticRoot R a n d v t=fun i↦(rootKKsq R a n d:ℂ)*mode R n (v i) t:=by
  have H:longitudinal d (fun i↦mode R n (v i) t)=0:=by
    unfold longitudinal mode
    calc _ = gauge (circumference R) n t* (∑ i,(d i:ℂ)*v i) := by
            rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
         _ = 0 := by rw [←longitudinal,V,mul_zero]
  unfold kineticRoot
  rw [root_mass_transverse d H]
  funext i
  rw [sub_eq_add_neg,actual_second_cov R0]
  unfold rootKKsq
  push_cast;ring
theorem shifted_tower{R:ℝ}(R0:0<R)(a:ℝ)(d:RealSix)(n k:ℤ):
    rootKKsq R (a+shift (circumference R) k) (n-k) d=rootKKsq R a n d:=by
  unfold rootKKsq momentum
  rw [geometric_shift R0];push_cast;ring

/-- Independent bosonic F1 covering-space length with supplied tension. -/
def transverseLength(α R a:ℝ)(n:ℤ)(d:RealSix):ℝ:=
  Real.sqrt ((∑ i,physical7 α (d i)^2)+(physical7 α a+2*Real.pi*dualRadius α R*n)^2)
def stringMass(α R a:ℝ)(n:ℤ)(d:RealSix):ℝ:=transverseLength α R a n d/(2*Real.pi*α)
theorem actual_length_sq{α R:ℝ}(A:0<α)(R0:0<R)(a:ℝ)(n:ℤ)(d:RealSix):
    (transverseLength α R a n d)^2=(2*Real.pi*α)^2*rootKKsq R a n d:=by
  unfold transverseLength
  rw [Real.sq_sqrt (by positivity)]
  have H:(∑ i,physical7 α (d i)^2)=(2*Real.pi*α)^2*massSq d:=by
    unfold physical7 massSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring
  rw [H]
  unfold physical7 dualRadius rootKKsq momentum
  ring
theorem winding_dictionary{α R:ℝ}(A:0<α)(R0:0<R)(a:ℝ)(n:ℤ)(d:RealSix):
    stringMass α R a n d=Real.sqrt (rootKKsq R a n d):=by
  have H:=actual_length_sq A R0 a n d
  have P:0≤transverseLength α R a n d:=Real.sqrt_nonneg _
  have Z:0<2*Real.pi*α:=by positivity
  have K:0≤rootKKsq R a n d:=by unfold rootKKsq massSq;positivity
  unfold stringMass
  apply (div_eq_iff Z.ne').2
  have Q:0≤Real.sqrt (rootKKsq R a n d)*(2*Real.pi*α):=by positivity
  apply (sq_eq_sq₀ P Q).mp
  rw [H,show (Real.sqrt (rootKKsq R a n d)*(2*Real.pi*α))^2=(2*Real.pi*α)^2*rootKKsq R a n d by rw [mul_pow,Real.sq_sqrt K];ring]
#print axioms literal_mode_derivative
#print axioms actual_second_cov
#print axioms transverse_mode
#print axioms shifted_tower
#print axioms winding_dictionary
end AdS5CFT4.Localization.CircleWindingSpectrum

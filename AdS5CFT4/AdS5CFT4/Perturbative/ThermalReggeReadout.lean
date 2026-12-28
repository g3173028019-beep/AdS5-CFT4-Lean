import AdS5CFT4.Perturbative.ThermalReggeCore
import AdS5CFT4.Gauge.ChaosShockFront

/-! Actual finite transverse-width Regge saddle (source
1412.6087 Eq.68,70--72) in d=4. The positive real
Gaussian limit is computed independently by measured
Euclidean Fourier transform. The fixed imaginary
heat-time phase is retained. For log-energy T and
τ=γ T, normalize by exp((1−γ μ²)T) τ^(−3/2);
the actual limiting transverse profile is Gaussian.
This is the selected leading curvature/Regge-pole
approximation, not the whole eikonal correlator. -/
noncomputable section
namespace AdS5CFT4.Perturbative.ThermalRegge
open Real Complex Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

def gaussianLimit (m:ℝ)(b:Q3):ℝ:=
  (Real.pi^(3/2:ℝ))*Real.exp (-‖b‖^2/4)/m^2

theorem actual_gaussian_limit_integral {m:ℝ}(M:0 < m)(c:ℝ)(b:Q3):
    (∫q,scaledDensity m c 0 b q)=((gaussianLimit m b:ℝ):ℂ):=by
  unfold scaledDensity gaussianLimit
  simp only [mul_zero,zero_mul,zero_add,add_zero]
  rw [integral_div]
  have H:=GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b:=(1:ℂ)) (by norm_num) Complex.I b
  have E:(∫q:Q3,Complex.exp (-(‖q‖^2:ℝ)+Complex.I*(⟪b,q⟫:ℂ)))=
      ((Real.pi^(3/2:ℝ):ℝ):ℂ)*Complex.exp ((-‖b‖^2/4:ℝ):ℂ):=by
    norm_num [Fintype.card_fin,Complex.I_sq] at H
    simpa only [Fintype.card_fin,neg_mul,one_mul,div_one,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.I_sq,neg_one_mul,mul_one,Complex.ofReal_div,
      Complex.ofReal_ofNat,Complex.ofReal_cpow Real.pi_pos.le] using H
  rw [E,←Complex.ofReal_exp]
  push_cast
  rfl

theorem core_profile_limit {m:ℝ}(M:0 < m)(c:ℝ)(b:Q3):
    Tendsto (fun R:ℝ=>((R^3:ℝ):ℂ)*rawKernel m c R b) atTop
      (𝓝 ((gaussianLimit m b:ℝ):ℂ)):=by
  simpa only [actual_gaussian_limit_integral M c b] using actual_scaled_limit M c b

theorem gaussianLimit_pos {m:ℝ}(M:0 < m)(b:Q3):0<gaussianLimit m b:=by
  unfold gaussianLimit
  positivity

def gamma (L H lam:ℝ):ℝ:=L^4/(2*H^2*sqrt lam)

theorem D3_string_intercept {L H lam:ℝ}(HL:0 < L)(HH:0 < H)(W:0 < lam):
    gamma L H lam*(AdS5CFT4.Gauge.Chaos.screen L H)^2=3/sqrt lam:=by
  unfold gamma AdS5CFT4.Gauge.Chaos.screen
  rw [div_pow,mul_pow,sq_sqrt (by norm_num:0≤(6:ℝ))]
  field_simp [HL.ne',HH.ne',show sqrt lam≠0 by positivity]
  <;>ring

/-- The actual source Regge kernel at scaled impact
distance x=√(γT)b, after moving the μ² heat factor
outside the original momentum integral. The energy
factor s is proportional to e^T; the overall
energy-independent Newton/coupling prefactor can
be reinstated without changing the rate. -/
def phaseKernel(m g c T:ℝ)(b:Q3):ℂ:=
  Complex.exp ((T-g*T*m^2:ℝ):ℂ)*
    Complex.exp (Complex.I*((c*m^2:ℝ):ℂ))*
    rawKernel m c (sqrt (g*T)) b/(2*(Real.pi:ℂ))^3

def coreNormalization(m g T:ℝ):ℝ:=
  Real.exp (-(1-g*m^2)*T)*(sqrt (g*T))^3

theorem physical_core_normalization(m g c T:ℝ)(b:Q3):
    ((coreNormalization m g T:ℝ):ℂ)*phaseKernel m g c T b=
      (Complex.exp (Complex.I*((c*m^2:ℝ):ℂ))/(2*(Real.pi:ℂ))^3)*
        ((((sqrt (g*T))^3:ℝ):ℂ)*rawKernel m c (sqrt (g*T)) b):=by
  unfold coreNormalization phaseKernel
  push_cast
  have E:Complex.exp (-(1-(g:ℂ)*(m:ℂ)^2)*(T:ℂ))*
      Complex.exp ((T:ℂ)-(g:ℂ)*T*(m:ℂ)^2)=1:=by
    rw [←Complex.exp_add,show -(1-(g:ℂ)*(m:ℂ)^2)*(T:ℂ)+((T:ℂ)-(g:ℂ)*T*(m:ℂ)^2)=0 by ring,
      Complex.exp_zero]
  calc
    _=(Complex.exp (-(1-(g:ℂ)*(m:ℂ)^2)*(T:ℂ))*Complex.exp ((T:ℂ)-(g:ℂ)*T*(m:ℂ)^2))*
      ((Complex.exp (Complex.I*((c:ℂ)*(m:ℂ)^2))/(2*(Real.pi:ℂ))^3)*
        (((sqrt (g*T):ℝ):ℂ)^3*rawKernel m c (sqrt (g*T)) b)):=by ring
    _=_:=by rw [E,one_mul]

theorem physical_core_limit {m g:ℝ}(M:0 < m)(G:0 < g)(c:ℝ)(b:Q3):
    Tendsto (fun T:ℝ=>((coreNormalization m g T:ℝ):ℂ)*phaseKernel m g c T b) atTop
      (𝓝 ((Complex.exp (Complex.I*((c*m^2:ℝ):ℂ))/(2*(Real.pi:ℂ))^3)*
        ((gaussianLimit m b:ℝ):ℂ))) :=by
  have H:Tendsto (fun T:ℝ=>sqrt (g*T)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop G)
  have E:=(core_profile_limit M c b).comp H
  apply (E.const_mul (Complex.exp (Complex.I*((c*m^2:ℝ):ℂ))/(2*(Real.pi:ℂ))^3)).congr
  intro T
  exact (physical_core_normalization m g c T b).symm

#print axioms actual_gaussian_limit_integral
#print axioms D3_string_intercept
#print axioms physical_core_limit
end AdS5CFT4.Perturbative.ThermalRegge

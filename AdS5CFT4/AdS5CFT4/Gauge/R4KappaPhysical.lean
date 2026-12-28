import AdS5CFT4.Gauge.R4KappaUV
import AdS5CFT4.Gauge.R4ChaosPoleMatch
/-! From the true mixed log-slope of the supplied static tensor
equation and the prescribed finite-part UV action to κ, at fixed
boundary T. Only the term quadratic in spatial momentum is used;
no inference of relaxation time from a shear-diffusion pole. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Kappa
open Real
open Filter
open scoped Topology
open AdS5CFT4.Gauge.R4Current (f)
open AdS5CFT4.Gauge.R4Chaos (radiusAtT fixed_radius_jet)

def radialWeight(p γ u:ℝ):ℝ:= -(f u)/u+γ*(B1 p u-A1 p u)
def qWeight(u:ℝ):ℝ:= -118*u^4*f u
theorem actual_radial_weight (p γ u:ℝ):
    radialWeight p γ u= -(f u)/u+γ*BA1 u+γ*p*qWeight u:=by
  unfold radialWeight BA1 B1 A1 qWeight f;ring
def radialLog(γ p u:ℝ):ℝ:=radialWeight p γ u*logSlope p γ u
def radialQ(γ u:ℝ):ℝ:=
    (-(f u)/u+γ*BA1 u)*qJet γ u+γ*qWeight u*(γ*bD u/(1+γ*b u))
theorem actual_radial_p_jet {γ u:ℝ}(hn:1+γ*b u≠0):
    HasDerivAt (fun p=>radialLog γ p u) (radialQ γ u) 0:=by
  have E:(fun p=>radialWeight p γ u)=(fun p=> -(f u)/u+γ*BA1 u+γ*p*qWeight u):=funext fun p=>actual_radial_weight p γ u
  have W:HasDerivAt (fun p=>radialWeight p γ u) (γ*qWeight u) 0:=by
    rw [E]
    convert (hasDerivAt_const (0:ℝ) (-(f u)/u+γ*BA1 u)).add
       (((hasDerivAt_id' (0:ℝ)).const_mul γ).mul_const (qWeight u)) using 1 <;>ring
  have J:=W.fun_mul (actual_p_derivative (u:=u) (γ:=γ) hn)
  convert J using 1
  · rfl
  · rw [actual_radial_weight 0 γ u]
    unfold radialQ logSlope slope profile
    norm_num;ring

theorem actual_radial_gamma_q_jet (u:ℝ):
    radialQ 0 u= -(f u)/u*aD u ∧
    HasDerivAt (fun γ=>radialQ γ u) (mixedFinite u) 0:=by
  have L:=actual_log_mixed_jet u
  constructor
  · unfold radialQ;rw [L.1];ring
  · have J:=(hasDerivAt_const (0:ℝ) (-(f u)/u)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (BA1 u))
    have P:=(hasDerivAt_const (0:ℝ) (1:ℝ)).add
      ((hasDerivAt_id' (0:ℝ)).mul_const (b u))
    have V:=((((hasDerivAt_id' (0:ℝ)).mul_const (bD u)).div P (by norm_num)))
    have V':=((hasDerivAt_id' (0:ℝ)).mul_const (qWeight u)).fun_mul V
    convert ((J.fun_mul L.2).add V') using 1
    · rfl
    · unfold mixedFinite
      simp [L.1,Pi.add_apply];ring

/-- The thermal finite part of the q² term in the retarded tensor
correlator after the explicit local counterterms, in the paper's
canonical normalization. Higher derivative boundary terms have no
q² finite contribution in the supplied UV scheme (the positive-u
powers in Appendix A; our other leaf checks the displayed local
q² terms). The sign of the retarded correlator agrees with
G_R=P−κ q_phys²/2. -/
def responseQ(H γ n:ℝ):ℝ:= n*H^4/(4*π^2)*(-1-20*γ)
def physicalQ(T γ n:ℝ):ℝ:=responseQ (radiusAtT T γ) γ n/(4*(radiusAtT T γ)^2)
def curvatureK(T γ n:ℝ):ℝ:= -2*physicalQ T γ n
theorem actual_absolute {T γ n:ℝ}(h:radiusAtT T γ≠0):
    curvatureK T γ n=n*(radiusAtT T γ)^2/(8*π^2)*(1+20*γ):=by
  unfold curvatureK physicalQ responseQ
  field_simp [h,pi_ne_zero];ring

theorem actual_kappa_jet {T:ℝ}(hT:0<T)(n:ℝ):
    curvatureK T 0 n=n*T^2/8∧
    HasDerivAt (fun γ=>curvatureK T γ n) (-10*(n*T^2/8)) 0:=by
  have R:=fixed_radius_jet T
  have P:0<radiusAtT T 0:=by rw [R.1];positivity
  constructor
  · rw [actual_absolute P.ne',R.1];norm_num;field_simp [pi_ne_zero]
  · have C:ContinuousAt (radiusAtT T) 0:=R.2.continuousAt
    have E:∀ᶠ t in 𝓝 (0:ℝ),radiusAtT T t≠0:=C.eventually_ne P.ne'
    have J:=(((R.2.pow 2).const_mul n).div_const (8*π^2)).fun_mul
      (((hasDerivAt_id' (0:ℝ)).const_mul 20).const_add 1)
    have K:(fun t=>curvatureK T t n)=ᶠ[𝓝 (0:ℝ)]
        (fun t=>n*(radiusAtT T t)^2/(8*π^2)*(1+20*t)):=by
      filter_upwards [E] with t ht;exact actual_absolute ht
    apply (J.congr_of_eventuallyEq K).congr_deriv
    simp only [Pi.pow_apply,R.1];norm_num;field_simp [pi_ne_zero];ring

/-- Compare the independently obtained first η correction 135γ.
The actual eta jet is an input from IIBShearFixedT, not derived
by rounding κ. This produces the conventional relative −145γ. -/
theorem ratio_to_shear {T n:ℝ}(hT:0<T)(hn:0<n){eta:ℝ→ℝ}
    (hE:eta 0=π*n*T^3/8)(dE:HasDerivAt eta (135*(π*n*T^3/8)) 0):
    HasDerivAt (fun γ=>π*T*curvatureK T γ n/eta γ) (-145) 0:=by
  have K:=actual_kappa_jet hT n
  have P:0<eta 0:=by rw [hE];positivity
  have J:=(K.2.const_mul (π*T)).div dE P.ne'
  convert J using 1
  rw [K.1,hE];field_simp [hT.ne',hn.ne',pi_ne_zero];ring
#print axioms actual_radial_p_jet
#print axioms actual_radial_gamma_q_jet
#print axioms actual_kappa_jet
#print axioms ratio_to_shear
end AdS5CFT4.Gauge.R4Kappa

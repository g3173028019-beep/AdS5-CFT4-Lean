import AdS5CFT4.Localization.CircleImageJets
import AdS5CFT4.Perturbative.XXXHalfFilledCauchy
/-! # True Fourier transforms of the p=2,3 image kernels
Reuse the independent actual Cauchy transform from the planar
spin-chain mathematics (same scalar kernel and Fourier convention,
not spin-chain physics). Differentiate the actual full-line Fourier
integral with respect to its positive radius using a locally
uniform L¹ majorant from CircleImageJets. The resulting exact
integral recurrence computes the p=2 and p=3 transforms, including
the nonconstant polynomial factor multiplying the exponential.
-/
noncomputable section
open Real Complex MeasureTheory Filter Set
open scoped FourierTransform Topology
namespace AdS5CFT4.Localization.CircleImageFourier
open CircleImageKernel CircleImageJets
open AdS4CFT3.MellinContactDoubleFourier
open AdS5CFT4.Perturbative.XXX.HalfFilled

def integrand(p r ξ x:ℝ):ℂ:=phase x ξ*(kernel p r x:ℂ)
def transform(p r ξ:ℝ):ℂ:=∫x:ℝ,integrand p r ξ x
def integrandJet(p r ξ x:ℝ):ℂ:=phase x ξ*(jet1 p x r:ℂ)
theorem measurable_integrand(p r ξ:ℝ):Measurable (integrand p r ξ):=by
  unfold integrand phase kernel;fun_prop
theorem measurable_jet(p r ξ:ℝ):Measurable (integrandJet p r ξ):=by
  unfold integrandJet phase jet1 kernel;fun_prop
theorem L1_integrand{p r:ℝ}(P:1 ≤ p)(R:0<r)(ξ:ℝ):Integrable (integrand p r ξ):=by
  apply (kernel_integrable P R).mono' (measurable_integrand p r ξ).aestronglyMeasurable
  filter_upwards [] with x
  simp [integrand,norm_mul,phase_norm,abs_of_pos (kernel_positive p (show 0<denom r x by unfold denom;positivity))]
theorem true_integrand_jet(p:ℝ){r:ℝ}(R:0<r)(ξ x:ℝ):
    HasDerivAt (fun r↦integrand p r ξ x) (integrandJet p r ξ x) r:=by
  have D:=((kernel_first p (c:=x) (x:=r) (by unfold denom;positivity)).ofReal_comp).const_mul (phase x ξ)
  unfold integrand integrandJet
  simpa only [kernel_sym p x] using D

theorem integral_radius_derivative{p r:ℝ}(P:1 ≤ p)(R:0<r)(ξ:ℝ):
    HasDerivAt (fun r↦transform p r ξ) (((-2*p*r:ℝ):ℂ)*transform (p+1) r ξ) r:=by
  let a:=r/2
  have A:0<a:=by unfold a;positivity
  let C:=2*p/a
  have C0:0 ≤ C:=by unfold C;positivity
  have B(y x:ℝ)(Y:y∈Ici a):‖integrandJet p y ξ x‖ ≤ C*kernel p a x:=by
    have Y0:=Set.mem_Ici.mp Y
    have D:a^2 ≤ denom x y:=by
      unfold denom
      nlinarith only [mul_nonneg (sub_nonneg.mpr Y0) (show 0 ≤ y+a by linarith),sq_nonneg x]
    have K:kernel p x y ≤ kernel p a x:=by
      unfold kernel
      apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
      nlinarith only [mul_nonneg (sub_nonneg.mpr Y0) (show 0 ≤ y+a by linarith)]
    unfold integrandJet
    rw [norm_mul,phase_norm,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (first_bound (show 0 ≤ p by linarith) A D).trans (mul_le_mul_of_nonneg_left K C0)
  have I:Integrable (fun x↦C*kernel p a x):=(kernel_integrable P A).const_mul C
  have H:HasDerivAt (fun r↦∫x:ℝ,integrand p r ξ x) (∫x:ℝ,integrandJet p r ξ x) r:=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun y x↦integrand p y ξ x)
      (F':=fun y x↦integrandJet p y ξ x) (Ici_mem_nhds (show a<r by unfold a;linarith))
      (Eventually.of_forall fun y↦(measurable_integrand p y ξ).aestronglyMeasurable)
      (L1_integrand P R ξ) (measurable_jet p r ξ).aestronglyMeasurable
      (Eventually.of_forall fun x y Y↦B y x Y) I
      (Eventually.of_forall fun x y Y↦true_integrand_jet p (A.trans_le (Set.mem_Ici.mp Y)) ξ x)).2
  unfold transform
  convert H using 1
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  unfold integrandJet integrand jet1
  rw [kernel_sym (p+1) x r]
  push_cast;ring

def freq(ξ:ℝ):ℝ:=2*Real.pi*|ξ|
def closed1(r ξ:ℝ):ℝ:=Real.pi/r*Real.exp (-freq ξ*r)
def closed2(r ξ:ℝ):ℝ:=Real.pi/(2*r^3)*(1+freq ξ*r)*Real.exp (-freq ξ*r)
def closed3(r ξ:ℝ):ℝ:=Real.pi/(8*r^5)*(3+3*freq ξ*r+(freq ξ*r)^2)*Real.exp (-freq ξ*r)

theorem actual_transform1{r:ℝ}(R:0<r)(ξ:ℝ):
    transform 1 r ξ=(closed1 r ξ:ℂ):=by
  have H:=cauchy_fourier R ξ
  rw [formula] at H
  have E:(fun x:ℝ↦integrand 1 r ξ x)=fun x↦((Real.pi/r:ℝ):ℂ)*(phase x ξ*cauchy r x):=by
    funext x
    unfold integrand AdS5CFT4.Perturbative.XXX.HalfFilled.cauchy kernel
    rw [Real.rpow_neg_one]
    have D:0<r^2+x^2:=by positivity
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr R.ne',Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Complex.ofReal_ne_zero.mpr D.ne']
  unfold transform
  simp_rw [E]
  rw [integral_const_mul,H]
  unfold closed1 decay freq
  push_cast
  ring

theorem jet_closed1{r:ℝ}(R:0<r)(ξ:ℝ):
    HasDerivAt (fun r↦closed1 r ξ) (-2*r*closed2 r ξ) r:=by
  have E:=(((hasDerivAt_id' r).const_mul (-freq ξ)).exp)
  have D:=((hasDerivAt_const r Real.pi).div (hasDerivAt_id' r) R.ne').mul E
  unfold closed1
  convert D using 1
  unfold closed2
  simp only [Pi.div_apply]
  field_simp [R.ne'];ring

theorem jet_closed2{r:ℝ}(R:0<r)(ξ:ℝ):
    HasDerivAt (fun r↦closed2 r ξ) (-4*r*closed3 r ξ) r:=by
  have E:=(((hasDerivAt_id' r).const_mul (-freq ξ)).exp)
  have Q:=((hasDerivAt_id' r).const_mul (freq ξ)).const_add 1
  have A:2*r^3≠0:=by positivity
  have D:=(((hasDerivAt_const r Real.pi).div (((hasDerivAt_id' r).pow 3).const_mul 2) A).mul Q).mul E
  unfold closed2
  convert D using 1
  unfold closed3
  norm_num [Pi.pow_apply]
  field_simp [R.ne'];ring

theorem actual_transform2{r:ℝ}(R:0<r)(ξ:ℝ):
    transform 2 r ξ=(closed2 r ξ:ℂ):=by
  have E:(fun r↦transform 1 r ξ)=ᶠ[𝓝 r](fun r↦(closed1 r ξ:ℂ)):=by
    filter_upwards [Ioi_mem_nhds R] with x X
    exact actual_transform1 X ξ
  have D:=(jet_closed1 R ξ).ofReal_comp.congr_of_eventuallyEq E
  have T:=integral_radius_derivative (p:=1) (by norm_num) R ξ
  have H:=T.unique D
  push_cast at H
  norm_num at H
  exact H.resolve_right R.ne'
theorem actual_transform3{r:ℝ}(R:0<r)(ξ:ℝ):
    transform 3 r ξ=(closed3 r ξ:ℂ):=by
  have E:(fun r↦transform 2 r ξ)=ᶠ[𝓝 r](fun r↦(closed2 r ξ:ℂ)):=by
    filter_upwards [Ioi_mem_nhds R] with x X
    exact actual_transform2 X ξ
  have D:=(jet_closed2 R ξ).ofReal_comp.congr_of_eventuallyEq E
  have T:=integral_radius_derivative (p:=2) (by norm_num) R ξ
  have H:=T.unique D
  push_cast at H
  norm_num at H
  exact H.resolve_right R.ne'
#print axioms integral_radius_derivative
#print axioms actual_transform1
#print axioms actual_transform2
#print axioms actual_transform3
end AdS5CFT4.Localization.CircleImageFourier

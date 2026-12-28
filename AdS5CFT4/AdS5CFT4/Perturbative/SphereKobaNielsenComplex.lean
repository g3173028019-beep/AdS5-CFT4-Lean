import AdS5CFT4.Perturbative.SphereKobaNielsenThreshold
import AdS5CFT4.Localization.VirasoroEuler

/-! Absolute convergence of the complex-parameter Koba–Nielsen
factor is precisely determined by the real exponents. On the
real convergence slice the true world-sheet integral provides
the independently derived Virasoro–Shapiro scalar Gamma
quotient. In particular the Gamma quotient away from that
domain is not a literal absolutely convergent area integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Sphere
open Real MeasureTheory

def complexKN(a b:ℂ)(z:ℂ):ℂ:=
  ((‖z‖^2:ℝ):ℂ)^(a-1)*((‖z-1‖^2:ℝ):ℂ)^(b-1)

theorem complex_norm(a b z:ℂ)(h0:z≠0)(h1:z≠1):
    ‖complexKN a b z‖=knKernel a.re b.re z:=by
  unfold complexKN knKernel
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos (norm_pos_iff.mpr h0)),
    Complex.norm_cpow_eq_rpow_re_of_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1)))]
  simp

theorem complexKN_measurable(a b:ℂ):Measurable (complexKN a b):=by
  have M(f:ℂ→ℂ)(h:Measurable f)(c:ℂ):Measurable (fun z=>f z ^ c):=by
    simp only [Complex.cpow_def]
    exact Measurable.ite (h (measurableSet_singleton 0)) measurable_const
      ((h.clog.mul measurable_const).cexp)
  unfold complexKN
  exact (M _ (by fun_prop) _).mul (M _ (by fun_prop) _)

theorem complex_absolute_iff(a b:ℂ):
    Integrable (complexKN a b) ↔ 0<a.re ∧ 0<b.re ∧ a.re+b.re<1:=by
  rw [←integrable_norm_iff (complexKN_measurable a b).aestronglyMeasurable]
  have H:(fun z=>‖complexKN a b z‖)=ᵐ[volume] knKernel a.re b.re:=by
    filter_upwards [volume.ae_ne (0:ℂ),volume.ae_ne (1:ℂ)] with z h0 h1
    exact complex_norm a b z h0 h1
  rw [integrable_congr H,kn_absolute_iff]

def reducedSphere(a b:ℝ):ℝ:= knIntegral a b / (π*(a+b)^2)

theorem actual_sphere_gamma(a b:ℝ)(ha:0<a)(hb:0<b)(hs:a+b<1):
    reducedSphere a b= -(Gamma a*Gamma b*Gamma (-(a+b)))/
      (Gamma (1-a)*Gamma (1-b)*Gamma (1+(a+b))):=by
  unfold reducedSphere
  rw [kn_gamma a b ha hb hs]
  have A:Gamma (1-a-b)= (-(a+b))*Gamma (-(a+b)):=by
    rw [show 1-a-b=-(a+b)+1 by ring,Gamma_add_one (by linarith)]
  have B:Gamma (1+(a+b))=(a+b)*Gamma (a+b):=by
    rw [add_comm 1,Gamma_add_one (by linarith)]
  rw [A,B]
  have hA:Gamma (1-a)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have hB:Gamma (1-b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have hC:Gamma (a+b)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hA,hB,hC,Real.pi_ne_zero,show a+b≠0 by linarith]

open AdS5CFT4.Localization.VirasoroEuler in
theorem sphere_lowEnergy_ratio(a b:ℝ)(ha:0<a)(hb:0<b)(hs:a+b<1):
    reducedSphere a b=amplitude (-a) (-b) (a+b)/(a*b*(a+b)):=by
  unfold reducedSphere amplitude
  rw [kn_gamma a b ha hb hs]
  rw [show 1-(-a)=a+1 by ring,show 1-(-b)=b+1 by ring,
    Gamma_add_one ha.ne',Gamma_add_one hb.ne',
    show 1-(a+b)=1-a-b by ring,
    show 1+(-a)=1-a by ring,show 1+(-b)=1-b by ring,
    show 1+(a+b)=(a+b)+1 by ring,Gamma_add_one (by linarith)]
  have hA:Gamma (1-a)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have hB:Gamma (1-b)≠0:=(Gamma_pos_of_pos (by linarith)).ne'
  have hC:Gamma (a+b)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hA,hB,hC,Real.pi_ne_zero,ha.ne',hb.ne',show a+b≠0 by linarith]
#print axioms complex_absolute_iff
#print axioms actual_sphere_gamma
#print axioms sphere_lowEnergy_ratio
end AdS5CFT4.Perturbative.Sphere

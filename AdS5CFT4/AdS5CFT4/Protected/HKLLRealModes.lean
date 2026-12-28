import AdS5CFT4.Protected.HKLLNormalizedBessel
import AdS5CFT4.Protected.HKLLMetricWave

/-! The actual analytic normalizable radial mode is real for all
real Fourier frequencies and momenta. This follows from the
fully summable real Bessel coefficient series, not by silently
discarding any imaginary part. -/
noncomputable section
namespace AdS5CFT4.Protected.HKLL
open Complex Real Set Filter
open scoped Topology

structure FourierMode where
  omega:ℝ
  p1:ℝ
  p2:ℝ
  p3:ℝ

def FourierMode.v(a:FourierMode):V4:=plane a.omega a.p1 a.p2 a.p3
def FourierMode.q(a:FourierMode):ℝ:=qSquare a.omega a.p1 a.p2 a.p3
def realMode(d:ℝ)(a:FourierMode)(z:ℝ):ℝ:=(smear d a.v z).re
def realPrime(d:ℝ)(a:FourierMode)(z:ℝ):ℝ:=(smearPrime d a.v z).re
def realSecond(d:ℝ)(a:FourierMode)(z:ℝ):ℝ:=(smearSecond d a.v z).re
lemma coefficient_real(d q:ℝ)(m:ℕ):
    besselCoefficient d q m=((Real.Gamma (d-1)*(-q/4)^m/
      ((m.factorial:ℝ)*Real.Gamma (d-1+(m:ℝ))):ℝ):ℂ):=by
  unfold besselCoefficient
  push_cast;rfl
theorem mode_is_real(d:ℝ)(hd:3<d)(a:FourierMode)(z:ℝ):
    smear d a.v z=(realMode d a z:ℂ):=by
  have H:=actual_bessel_expansion d hd a.omega a.p1 a.p2 a.p3 z
  have J:=Complex.imCLM.hasSum H
  have O(m:ℕ):Complex.imCLM ((z^d:ℝ)*besselCoefficient d a.q m*((z:ℂ)^2)^m)=0:=by
    rw [coefficient_real]
    change (((z^d:ℝ):ℂ)*(_ :ℂ)*((z:ℂ)^2)^m).im=0
    simp only [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_im]
  change HasSum (fun m=>Complex.imCLM ((z^d:ℝ)*besselCoefficient d a.q m*((z:ℂ)^2)^m)) (smear d a.v z).im at J
  simp_rw [O] at J
  have E:(smear d a.v z).im=0:=J.unique hasSum_zero
  apply Complex.ext
  · simp [realMode]
  · simp [E]
lemma real_jet(d:ℝ)(hd:3<d)(a:FourierMode)(z:ℝ)(hz:0<z):
    HasDerivAt (realMode d a) (realPrime d a z) z:=by
  have H:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (smear_jet d hd a.v z hz)
  exact H
lemma real_second_jet(d:ℝ)(hd:3<d)(a:FourierMode)(z:ℝ)(hz:0<z):
    HasDerivAt (realPrime d a) (realSecond d a z) z:=by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (smear_second_jet d hd a.v z hz)
lemma real_second_actual(d:ℝ)(hd:3<d)(a:FourierMode)(z:ℝ)(hz:0<z):
    deriv (deriv (realMode d a)) z=realSecond d a z:=by
  have E:deriv (realMode d a)=ᶠ[𝓝 z] realPrime d a:=by
    filter_upwards [Ioi_mem_nhds hz] with y hy using (real_jet d hd a y hy).deriv
  rw [E.deriv_eq,(real_second_jet d hd a z hz).deriv]
theorem real_mode_ODE(d:ℝ)(hd:3<d)(a:FourierMode)(z:ℝ)(hz:0<z):
    z^2*realSecond d a z-3*z*realPrime d a z+
      (a.q*z^2-d*(d-4))*realMode d a z=0:=by
  have H:=actual_radial_KG d hd a.omega a.p1 a.p2 a.p3 z hz
  dsimp only at H
  change (z:ℂ)^2*deriv (deriv (smear d a.v)) z-3*(z:ℂ)*deriv (smear d a.v) z+
      ((a.q:ℂ)*(z:ℂ)^2-(d:ℂ)*((d:ℂ)-4))*smear d a.v z=0 at H
  rw [actual_second d hd a.v z hz,(smear_jet d hd a.v z hz).deriv] at H
  have J:=congrArg Complex.re H
  simpa [realSecond,realPrime,realMode,Complex.sub_re,Complex.mul_re,Complex.add_re,
    ←Complex.ofReal_pow] using J
theorem real_mode_boundary(d:ℝ)(hd:3<d)(a:FourierMode):
    Tendsto (fun z:ℝ=>realMode d a z/z^d) (𝓝[>] 0) (𝓝 1):=by
  have H:=Complex.continuous_re.continuousAt.tendsto.comp (actual_normalizable_boundary d hd a.v)
  change Tendsto (fun z:ℝ=>(smear d a.v z/(z^d:ℝ)).re) (𝓝[>] 0) (𝓝 ((1:ℂ).re)) at H
  simpa [realMode,Complex.div_ofReal_re] using H
#print axioms mode_is_real
#print axioms real_mode_ODE
#print axioms real_mode_boundary
end AdS5CFT4.Protected.HKLL

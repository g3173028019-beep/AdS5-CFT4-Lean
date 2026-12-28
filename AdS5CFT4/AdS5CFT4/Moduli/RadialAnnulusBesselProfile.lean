import AdS5CFT4.Moduli.RadialAnnulusBesselMoments
/-! Actual positive global solution of the transformed BF scalar
radial equation at any fixed real Euclidean momentum. No
assumption on a special-function normalizable branch at infinity. -/
noncomputable section
namespace AdS5CFT4.Moduli.RadialAnnulus
open Real

def besselProfile(p s:ℝ):ℝ:=besselMoment 0 (p*exp s)
def besselProfileD(p s:ℝ):ℝ:=(p*exp s)*besselMoment 1 (p*exp s)

theorem bessel_profile_jet(p s:ℝ):
    HasDerivAt (besselProfile p) (besselProfileD p s) s:=by
  have J:HasDerivAt (fun u=>p*exp u) (p*exp s) s:=(hasDerivAt_exp s).const_mul p
  convert (true_bessel_moment_jet 0 (p*exp s)).comp s J using 1
  · rfl
  · unfold besselProfileD
    ring

theorem bessel_profile_second(p s:ℝ):
    HasDerivAt (besselProfileD p) (potential 0 (p^2) s*besselProfile p s) s:=by
  have J:HasDerivAt (fun u=>p*exp u) (p*exp s) s:=(hasDerivAt_exp s).const_mul p
  apply (J.fun_mul ((true_bessel_moment_jet 1 (p*exp s)).comp s J)).congr_deriv
  unfold potential besselProfile
  rw [show exp (2*s)=exp s^2 by rw [pow_two,←exp_add];congr 1;ring]
  simp only [Function.comp_apply]
  norm_num
  rw [actual_bessel_equation (p*exp s)]
  ring

def besselSolution(p:ℝ):Solution 0 (p^2) where
  val:=besselProfile p
  d:=besselProfileD p
  jet:=bessel_profile_jet p
  dc:=continuous_iff_continuousAt.mpr (fun s=>(bessel_profile_second p s).continuousAt)
  second:=bessel_profile_second p

theorem bessel_profile_positive(p s:ℝ):0<(besselSolution p).val s:=
  true_bessel_zero_positive _

#print axioms bessel_profile_jet
#print axioms bessel_profile_second
#print axioms bessel_profile_positive
end AdS5CFT4.Moduli.RadialAnnulus

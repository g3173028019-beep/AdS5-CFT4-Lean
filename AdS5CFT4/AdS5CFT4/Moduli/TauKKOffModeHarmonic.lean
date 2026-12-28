import AdS5CFT4.Protected.IIBExternalAngularGradient
import AdS5CFT4.Protected.S5SpectralGeodesicLap
import AdS5CFT4.Protected.MixedKKScalarSphere
/-! The genuine degree-three harmonic component in the cubic
self-source of the selected charged degree-one S5 field.
The ambient harmonic polynomial and its actual geodesic
Laplace–Beltrami eigenvalue use the independent traceless-slot
construction, not a new assigned angular mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.TauOffMode
open AdS5CFT4.Protected
open KK.Polarization KK.ThreeForm MixedExchange S5Spectral
open Complex MvPolynomial Finset
open scoped BigOperators ComplexConjugate

def Y(s:RoundFive.S):ℂ:=selectedGlobal 1 s
def u(s:RoundFive.S):ℝ:=normSq (Y s)
def H(s:RoundFive.S):ℂ:=Y s*((u s:ℂ)-1/8)

def p3:P:=C (1/8:ℂ)*slot 1 KK.ThreeForm.polarBar KK.ThreeForm.polar

theorem p3_harmonic:lap p3=0:=by
  unfold p3
  rw [C_mul',map_smul,slot_harmonic 1 _ _ KK.ThreeForm.polar_null,smul_zero]

theorem p3_homogeneous:p3.IsHomogeneous 3:=
  (slot_hom 1 _ _).C_mul _

theorem actual_geodesic_harmonic(x:ShapeTensor.V)(F:ShapeTensor.Frame x):
    sphereRough p3 x F= -21*evalReal p3 x:=by
  rw [actual_geometric_Lap p3 x F 1 p3_homogeneous,p3_harmonic]
  norm_num [evalReal]

theorem actual_harmonic_read(s:RoundFive.S):
    evalReal p3 (KK.InternalTwo.sphereCart s)=H s:=by
  have C:ShapeTensor.castV (KK.InternalTwo.sphereCart s)=RoundFive.real6 s:=by
    funext i
    exact real6_real s i
  unfold evalReal p3
  rw [C,map_mul,eval_C,slot,map_sub,mark,map_mul,map_pow,map_mul,eval_C,read_lin,read_lin,
    map_mul,eval_radius,map_pow,read_lin]
  change (1/8:ℂ)*(RoundFive.harmonic KK.ThreeForm.polarBar s*(RoundFive.harmonic KK.ThreeForm.polar s)^2-
    aCoeff 1 KK.ThreeForm.polarBar KK.ThreeForm.polar*
      (RoundFive.scalar (RoundFive.real6 s) (RoundFive.real6 s)*(RoundFive.harmonic KK.ThreeForm.polar s)^1))=_
  have E:RoundFive.scalar (RoundFive.real6 s) (RoundFive.real6 s)=1:=by
    rw [←C]
    unfold RoundFive.scalar ShapeTensor.castV
    have U:=KK.InternalTwo.sphere_unit_norm s
    unfold KK.InternalTwo.q6 at U
    simp only [pow_two] at U
    exact_mod_cast U
  have A:aCoeff 1 KK.ThreeForm.polarBar KK.ThreeForm.polar=1/2:=by
    unfold aCoeff
    rw [show RoundFive.scalar KK.ThreeForm.polarBar KK.ThreeForm.polar=2 by
      unfold RoundFive.scalar
      simp_rw [mul_comm]
      exact KK.ThreeForm.polar_pair]
    norm_num
  rw [E,A,KK.ThreeForm.polar_conjugate]
  unfold H u Y selectedGlobal
  simp only [pow_one,one_mul]
  rw [normSq_div,show normSq (2:ℂ)=4 by norm_num]
  push_cast
  rw [normSq_eq_conj_mul_self]
  ring

theorem actual_cubic_split(s:RoundFive.S):
    (u s:ℂ)*Y s=Y s/8+H s:=by unfold H;ring

#print axioms p3_harmonic
#print axioms actual_geodesic_harmonic
#print axioms actual_harmonic_read
end AdS5CFT4.Moduli.TauOffMode

import AdS5CFT4.SUSY.Lorentz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Selected free current mode matrix elements. For a canonically
normalized complex scalar, the spatial current qφ†↔∂φ gives
diagonal q p_z/E and opposite-particle pair q p_z/E (up to a
common phase); the derivative momenta differ by twice p_z and
the two mode normalizations multiply to 1/(2E). For a chiral
Weyl field use actual two-component helicity projectors of σ·n,
not a guessed longitudinal/transverse polarization weight. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeCurrent
open Real Matrix MeasureTheory Set
open AdS5CFT4.SUSY (Bispinor pauli)
open scoped Matrix

def scalarAmplitude(q E p p':ℝ):ℝ:=q*(p+p')/(2*E)
theorem scalar_number_pair(q E p:ℝ)(hE:0<E):
    scalarAmplitude q E p p=q*p/E∧
    (scalarAmplitude q E p p)^2=q^2*(p/E)^2:=by
  -- The second formula is the square of the same amplitude.
  constructor
  · unfold scalarAmplitude;ring
  · unfold scalarAmplitude;ring

def hel(s x y z:ℝ):Bispinor:=(1/2:ℂ) • pauli ⟨1,s*x,s*y,s*z⟩
def sigmaZ:Bispinor:=pauli ⟨0,0,0,1⟩
theorem actual_hel_projector(x y z:ℝ)(h:x^2+y^2+z^2=1):
    hel 1 x y z*hel 1 x y z=hel 1 x y z:=by
  ext i j;fin_cases i <;>fin_cases j <;>apply Complex.ext <;>
    norm_num [hel,pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [h]
theorem actual_hel_antiparticle(x y z:ℝ):hel 1 x y z+hel (-1) x y z=1:=by
  ext i j;fin_cases i <;>fin_cases j <;>apply Complex.ext <;>
    norm_num [hel,pauli,Matrix.add_apply,Matrix.one_apply,Matrix.smul_apply,smul_eq_mul,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;>ring
theorem actual_fermion_diagonal(x y z:ℝ):
    (hel 1 x y z*sigmaZ).trace=(z:ℂ):=by
  apply Complex.ext <;>norm_num [pow_two,hel,sigmaZ,pauli,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;>ring
theorem actual_fermion_pair(x y z:ℝ)(h:x^2+y^2+z^2=1):
    (hel 1 x y z*sigmaZ*hel (-1) x y z*sigmaZ).trace=((1-z^2:ℝ):ℂ):=by
  apply Complex.ext <;>norm_num [pow_two,hel,sigmaZ,pauli,Matrix.mul_apply,Matrix.trace,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [h]

def angularNumber:ℝ:=∫θ in Ioo 0 π,∫φ in Ioo (-π) π,(cos θ)^2*sin θ
def angularPairF:ℝ:=∫θ in Ioo 0 π,∫φ in Ioo (-π) π,(1-(cos θ)^2)*sin θ
theorem angular_z_radial:(∫θ in Ioo (0:ℝ) π,(cos θ)^2*sin θ)=2/3:=by
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le]
  have J(θ:ℝ):HasDerivAt (fun t:ℝ=> -(cos t)^3/3) ((cos θ)^2*sin θ) θ:=by
    convert ((Real.hasDerivAt_cos θ).pow 3).neg.div_const 3 using 1
    norm_num;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>J θ)
    ((show Continuous (fun θ:ℝ=>(cos θ)^2*sin θ) by fun_prop).intervalIntegrable _ _)]
  norm_num
theorem az_inner(θ:ℝ):(∫φ in Ioo (-π) π,(cos θ)^2*sin θ)=2*π*((cos θ)^2*sin θ):=by
  rw [integral_const]
  simp [volume_real_Ioo_of_le (by linarith [pi_pos]:-π≤π)]
  ring <;>simp
theorem angular_z_mass:angularNumber=4*π/3:=by
  unfold angularNumber
  simp_rw [az_inner,integral_const_mul,angular_z_radial]
  ring
theorem angular_pair_mass:angularPairF=8*π/3:=by
  unfold angularPairF
  have E(θ:ℝ):(1-cos θ^2)*sin θ=sin θ^3:=by nlinarith [congrArg (fun u:ℝ=>u*sin θ) (cos_sq_add_sin_sq θ)]
  have inner(θ:ℝ):(∫φ in Ioo (-π) π,sin θ^3)=2*π*sin θ^3:=by
    rw [integral_const]
    simp [volume_real_Ioo_of_le (by linarith [pi_pos]:-π≤π)]
    ring <;>simp
  simp_rw [E,inner]
  have A:(∫θ in Ioo (0:ℝ) π,sin θ^3)=4/3:=by
    have I:IntegrableOn (fun θ:ℝ=>sin θ) (Ioo 0 π):=
      (Real.continuous_sin.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have J:IntegrableOn (fun θ:ℝ=>cos θ^2*sin θ) (Ioo 0 π):=
      ((show Continuous (fun θ:ℝ=>cos θ^2*sin θ) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have B:(∫θ in Ioo (0:ℝ) π,sin θ)=2:=by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le,integral_sin]
      norm_num
    have E2:(fun θ:ℝ=>sin θ^3)=fun θ=>sin θ-cos θ^2*sin θ:=by
      funext θ;rw [←E];ring
    rw [E2,integral_sub I J,B,angular_z_radial];norm_num
  rw [integral_const_mul,A];ring
#print axioms actual_hel_projector
#print axioms actual_fermion_pair
#print axioms angular_z_mass
#print axioms angular_pair_mass
end AdS5CFT4.Gauge.FreeCurrent

import AdS5CFT4.Gauge.GlobalDiracPhysicalMode
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! A concrete nonzero selected κ=+3/2 angular mode, rather than
an existence assumption at the bottom of the dilatino tower.
Constant two-component spinor components in the genuine
quaternion frame have D_i Y=0, but Ω_i=−iσ_i/2 is nonzero;
hence the original covariant S³ Dirac eigenvalue is κ=+3/2.
The ground E=7/2 radial lower vanishes. Its true compact
norm is ∫₀¹ x(1−x)/2 dx=1/12. For the constant unit Pauli spinor
angular norm 2π², the full physical radial×angular normalization
is √6/π. No complete angular spectrum is inferred. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac
open Matrix Complex Real Polynomial MeasureTheory Set
open AdS5CFT4.SUSY AdS5CFT4.SUSY.SchurKK
open AdS4CFT3.OneLoop.Frame (eps H frame)
open scoped Topology Polynomial BigOperators

theorem actual_constant_spin(i:Fin 3):
    sphereSpin i=(-I/2:ℂ)•sig i:=by
  fin_cases i <;>ext a b <;>fin_cases a <;>fin_cases b <;>
    norm_num [sphereSpin,eps,sig,pauli,Fin.sum_univ_three,Fin.sum_univ_two,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.add_apply,I_mul_I] <;>ring_nf <;>simp [I_sq] <;>ring

theorem actual_const_angular_jet(Y:TwoVector)(a:Fin 3)(i:Two)(q:H):
    fderiv ℝ (fun _:H=>Y i) q (frame a q)=0:=by simp
theorem actual_sphere_ground(Y:TwoVector):
    sphereDirac Y (fun _=>0)=(-I*(3/2:ℂ))•Y:=by
  unfold sphereDirac
  simp_rw [actual_constant_spin,zero_add,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    sig_square,Matrix.one_mulVec]
  ext i
  simp [Fin.sum_univ_three,Finset.sum_apply,smul_eq_mul] <;>ring
def unitSpin:TwoVector:=![1,0]
theorem true_unit_spin:∑i:Two,Complex.normSq (unitSpin i)=1:=by
  norm_num [unitSpin,Fin.sum_univ_two]

namespace Regular
open GlobalGraviton (Kind P)
open AdS5CFT4.Moduli.GlobalKG (poly normalized_mode)
theorem groundP:P .vector 0 0=1:=by
  unfold P
  simp [poly,AdS4CFT3.GlobalSpectrum.truncPoly,AdS4CFT3.GlobalSpectrum.coeff_zero]
theorem ground_qpoly:qpoly false 0 0=0:=by
  unfold qpoly
  norm_num [eff,kappa,GlobalGraviton.alpha,groundP]
theorem actual_ground_lower(ρ:ℝ)(sp:0<Real.sin ρ)(cp:0<Real.cos ρ):
    lower false 0 0 ρ=0:=by
  rw [actual_lower_profile false 0 0 sp cp]
  simp [lowerProfile,ground_qpoly]
theorem true_ground_frequency:frequency false 0 0=7/2:=by rw [actual_energy];norm_num
theorem actual_ground_Dirac {L ρ:ℝ}(lp:0<L)(sp:0<Real.sin ρ)(cp:0<Real.cos ρ):
    actualDirac (A L ρ) (B L ρ) (AD L ρ) (BD L ρ) (massDimensionless/L)
      (physicalPsi L false 0 0 unitSpin 0 ρ)
      (fieldJet L ρ (frequency false 0 0)
        (originalMode false 0 0 ρ).1 (originalMode false 0 0 ρ).2
        (deriv (originalMode false 0 0) ρ).1 (deriv (originalMode false 0 0) ρ).2
        unitSpin (fun _=>0))=0:=by
  apply actual_IIB_selected_Dirac lp sp cp false 0 0 unitSpin (fun _=>0)
  simpa [kappa] using actual_sphere_ground unitSpin

def groundDensity(x:ℝ):ℝ:=GlobalGraviton.normDensity .vector 0 0 x+lowerDensity false 0 0 x
theorem exact_ground_density {x:ℝ}(xp:0<x)(xh:x<1):
    groundDensity x=x*(1-x)/2:=by
  unfold groundDensity
  rw [GlobalGraviton.exact_norm_density .vector 0 0 xp xh,actual_lower_norm_density false 0 0 xp xh]
  simp [groundP,ground_qpoly,GlobalGraviton.nu]
  ring

theorem actual_ground_norm:∫ x in Ioo (0:ℝ) 1,groundDensity x=1/12:=by
  rw [setIntegral_congr_fun measurableSet_Ioo (fun x hx=>exact_ground_density hx.1 hx.2),
      ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num:(0:ℝ)≤1)]
  have C:Continuous (fun x:ℝ=>x*(1-x)/2):=by fun_prop
  have D(x:ℝ):HasDerivAt (fun x:ℝ=>x^2/4-x^3/6) (x*(1-x)/2) x:=by
    convert (((hasDerivAt_id x).pow 2).div_const 4).sub (((hasDerivAt_id x).pow 3).div_const 6) using 1
    · rfl
    · simp;ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>D x) (C.intervalIntegrable _ _)]
  norm_num
theorem actual_angular_area:AdS5CFT4.Moduli.Global.area3.real Set.univ=2*Real.pi^2:=
    AdS5CFT4.Moduli.Global.unit3_area
theorem normalized_ground_amplitude:
    (Real.sqrt 6/Real.pi)^2*(1/12)*(2*Real.pi^2)=1:=by
  rw [div_pow,sq_sqrt (by norm_num:(0:ℝ)≤6)]
  field_simp [pi_ne_zero] <;>ring
#print axioms actual_sphere_ground
#print axioms actual_ground_Dirac
#print axioms actual_ground_norm
#print axioms normalized_ground_amplitude
end Regular
end AdS5CFT4.Gauge.GlobalDirac

import AdS5CFT4.SUSY.LorentzInversionGamma
import AdS5CFT4.SUSY.LorentzInversionMonodromy

/-! Actual normalized t-channel collinear inversion of the
crossed identity with equal external dimensions, for the
convergent real range and integer h=k+1. Source Caron–Huot
1703.00278 (4.7), a=b=0 and τ'=-2d. Identity of this selected
kernel does not assert the complete Lorentzian inversion
formula or the existence of interacting analytic spin families. -/
noncomputable section
namespace AdS5CFT4.SUSY.LorentzInversion
open MeasureTheory Set Filter Real
open PositiveBlock

def physicalKernel(k:ℕ)(d z:ℝ):ℝ:=
 kappa k*realSeed (height k) z*(dDisc d (1-z)).re/z^2

lemma actual_kernel_eq(k:ℕ)(d:ℝ){z:ℝ}(hz:0<z)(h1:z<1):
 physicalKernel k d z=normalizedKernel k d z:=by
 unfold physicalKernel normalizedKernel
 rw [actual_dDisc (r:=1-z) (by linarith) (by linarith),Complex.ofReal_re,sub_sub_cancel,
  rawKernel_actual k d hz h1]
 ring

theorem actual_identity_integral(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 (∫z in Ioo (0:ℝ) 1,physicalKernel k d z)=closedCoef k d:=by
 rw [←actual_inversion_gamma k hd h1]
 apply integral_congr_ae
 filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with z hz
 exact actual_kernel_eq k d hz.1 hz.2

theorem actual_identity_integrable(k:ℕ){d:ℝ}(hd:0<d)(h1:d<1):
 IntegrableOn (physicalKernel k d) (Ioo (0:ℝ) 1):=by
 apply (normalized_integrable k hd h1).congr
 filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with z hz
 exact (actual_kernel_eq k d hz.1 hz.2).symm

/-- The genuine continued values at both loop endpoints
coincide on the complex interior at integer d=2, hence the
bare pointwise kernel vanishes there. -/
theorem integer_physical_interior(k:ℕ){z:ℝ}(hz:0<z)(h1:z<1):
 physicalKernel k 2 z=0:=by
 unfold physicalKernel
 rw [integer_dDisc_interior (r:=1-z) (by linarith) (by linarith),Complex.zero_re,mul_zero,zero_div]

theorem integer_physical_integral(k:ℕ):
 (∫z in Ioo (0:ℝ) 1,physicalKernel k 2 z)=0:=by
 calc
  _=∫ z in Ioo (0:ℝ) 1,(0:ℝ):=by
   apply integral_congr_ae
   filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with z hz
   exact integer_physical_interior k hz.1 hz.2
  _=0:=by simp

theorem integer_endpoint_difference(k:ℕ)(hk:0<k):
 (∫z in Ioo (0:ℝ) 1,physicalKernel k 2 z)=0∧0<closedCoef k 2:=
 ⟨integer_physical_integral k,closed_at_two_positive k hk⟩

#print axioms actual_kernel_eq
#print axioms actual_identity_integral
#print axioms actual_identity_integrable
#print axioms integer_physical_interior
#print axioms integer_endpoint_difference
end AdS5CFT4.SUSY.LorentzInversion

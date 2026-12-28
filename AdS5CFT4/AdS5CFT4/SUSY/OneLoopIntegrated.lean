import AdS5CFT4.SUSY.BoxKelvin
import AdS5CFT4.Localization.MassIntegrated

/-! # Separated-point and sphere one-loop integrated 2222 responses
Use the same position-space scalar box on both sides of |z|=1. The factor
r⁻² on the exterior slice is its genuine inversion law, proved before
integrating with the radial Jacobian. Diagram and external-leg conventions
are those of Dorigoni–Green–Wen (2.3), (5.10); the identification of this
box and its color factor with the SYM Born insertion is physical input.
The independent finite-rank sphere limit is an actual Gaussian integral.
-/
open Set MeasureTheory Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.BoxPeriod
open Localization Localization.BoxAngular Localization.BoxParameter Localization.BoxRadial

theorem weight_inv {r:ℝ} (r0:r≠0) (θ:ℝ) : weight r⁻¹ θ=weight r θ := by
  unfold weight;rw [inv_d θ r0];ring_nf;field_simp

theorem slice_inv {r:ℝ} (hr:1≤r) : slice r=(r^2)⁻¹*slice r⁻¹ := by
  have P:0<r:=zero_lt_one.trans_le hr
  rw [slice,slice,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro θ hθ
  change weight r θ * smallBox r θ = (r^2)⁻¹*(weight r⁻¹ θ*smallBox r⁻¹ θ)
  rw [kelvin hθ.1 hθ.2 hr,weight_inv P.ne'];ring

theorem inner_int : Integrable slice μ := by
  by_contra bad
  have H:=folded
  rw [integral_undef bad] at H
  have Z:0<MassKernel.moment 3 := by
    apply (MassKernel.sum_moment (by decide:1<3)).tsum_pos (fun i↦ by have :=MassKernel.p_pos i;positivity) 0
    norm_num [MassKernel.p]
  linarith [mul_pos pi_pos Z]

private theorem image_inv : (fun r:ℝ↦r⁻¹) '' Ioo 0 1 = Ioi 1 := by
  ext x
  constructor
  · rintro ⟨r,hr,rfl⟩;exact (one_lt_inv₀ hr.1).mpr hr.2
  · intro hx
    have X:0<x:=zero_lt_one.trans hx
    exact ⟨x⁻¹,⟨inv_pos.mpr X,(inv_lt_one₀ X).mpr hx⟩,inv_inv x⟩

private theorem pull (r:ℝ) (h:r∈Ioo (0:ℝ) 1) :
    |-(r^2)⁻¹| • slice r⁻¹ = slice r := by
  rw [slice_inv ((one_lt_inv₀ h.1).mpr h.2).le,inv_inv,abs_neg,abs_of_nonneg (by positivity : 0≤(r^2)⁻¹),smul_eq_mul]
  field_simp [h.1.ne']

private theorem inv_deriv (x:ℝ) (hx:x∈Ioo (0:ℝ) 1) :
    HasDerivWithinAt (fun t:ℝ↦t⁻¹) (-(x^2)⁻¹) (Ioo 0 1) x := (hasDerivAt_inv hx.1.ne').hasDerivWithinAt

theorem outer_int : IntegrableOn slice (Ioi (1:ℝ)) := by
  rw [←image_inv,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo inv_deriv inv_injective.injOn]
  exact inner_int.congr ((ae_restrict_mem measurableSet_Ioo).mono (fun r hr↦(pull r hr).symm))

theorem outer_value : ∫ r in Ioi (1:ℝ),slice r = ∫ r,slice r ∂μ := by
  rw [←image_inv,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo inv_deriv inv_injective.injOn]
  exact setIntegral_congr_fun measurableSet_Ioo pull

theorem all_radius : ∫ r in Ioi (0:ℝ),slice r = 3*π/2*MassKernel.moment 3 := by
  rw [←Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi _ outer_int,
      integral_Ioc_eq_integral_Ioo,outer_value,folded];ring
  change Integrable slice (volume.restrict (Ioc 0 1))
  rw [←restrict_Ioo_eq_restrict_Ioc];exact inner_int

/-- DGW normalization of the four-dimensional integrated Mellin-zero
moment; this is not the −2/π convention for unit-normalized external legs. -/
def iTwo (T:ℝ→ℝ→ℝ) : ℝ := -8/π * ∫ r in Ioi (0:ℝ), ∫ θ,
   r^3*sin θ^2/(D r θ)^2*T r θ ∂angles
def ladder (r θ:ℝ) := D r θ/r^2*smallBox r θ

theorem box_integral : iTwo ladder = -12*MassKernel.moment 3 := by
  have H (r:ℝ) (hr:0<r) : (∫ θ,r^3*sin θ^2/(D r θ)^2*ladder r θ ∂angles)=slice r := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    unfold weight ladder
    field_simp [hr.ne',(dpos hθ.1 hθ.2 r).ne']
  have T : (∫ r in Ioi (0:ℝ),∫ θ,r^3*sin θ^2/(D r θ)^2*ladder r θ ∂angles)=∫ r in Ioi (0:ℝ),slice r := setIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ H r hr)
  unfold iTwo;rw [T,all_radius];field_simp <;> ring

def rawOne (N:ℕ) (r θ:ℝ) := -((N:ℝ)^2-1)/8*ladder r θ

theorem one_loop (N:ℕ) : iTwo (rawOne N) = 3/2*((N:ℝ)^2-1)*MassKernel.moment 3 := by
  have line (c:ℝ) : iTwo (fun r θ↦c*ladder r θ)=c*iTwo ladder := by
    unfold iTwo
    simp_rw [show ∀ a b:ℝ,a*(c*b)=c*(a*b) by intro a b;ring,integral_const_mul];ring
  change iTwo (fun r θ ↦ (-((N:ℝ)^2-1)/8)*ladder r θ)=_
  rw [line,box_integral];ring

/-- No all-coupling Ward or instanton assumption is used in this match of
the first perturbative coefficients from the two independent integrals. -/
theorem separated_to_sphere {N:ℕ} (N0:0<N) :
    Tendsto (fun s:ℝ↦MassModular.G N s/(4*N*s^2)) (𝓝[≠] 0) (𝓝 (iTwo (rawOne N))) := by
  rw [one_loop];exact MassIntegrated.weak N0

#print axioms box_integral
#print axioms separated_to_sphere
end AdS5CFT4.SUSY.BoxPeriod

import AdS5CFT4.Localization.BoxParameter
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Kelvin inversion of the actual Euclidean 2222 one-loop box
Do not define the exterior chart by crossing. For *every* positive radius
use the same Feynman-parameter integral. Inverting its integration variable
maps the log-density outside the unit sphere to minus the inside density;
this proves the required weight-two inversion, including the other sheet
of the radial parametrization. The angle poles are excluded (zero measure).
-/
open Real MeasureTheory Set
open scoped Interval
noncomputable section
namespace AdS5CFT4.SUSY.BoxPeriod
open Localization.BoxAngular Localization.BoxParameter Localization.BoxRadial

def density (θ x:ℝ) := -2*log x/D x θ
def primitive (θ r:ℝ) := ∫ x in 0..r,density θ x

theorem dpos {θ:ℝ} (θ0:0<θ) (θπ:θ<π) (x:ℝ) : 0<D x θ := by
  have h : D x θ=(x-cos θ)^2+(sin θ)^2 := by unfold D;linear_combination -(sin_sq_add_cos_sq θ)
  rw [h]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi θ0 θπ))

theorem inv_d (θ:ℝ) {x:ℝ} (x0:x≠0) : D x⁻¹ θ=D x θ/x^2 := by unfold D;field_simp;ring

theorem scaled_param {r:ℝ} (r0:0<r) (θ:ℝ) :
    smallBox r θ=r⁻¹*primitive θ r := by
  rw [smallBox,μ,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have H : (∫ t in (0:ℝ)..1,param r θ t) = ∫ t in (0:ℝ)..1,density θ (r*t) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change param r θ t = density θ (r*t)
    unfold param density;rw [log_mul r0.ne' ht.1.ne'];ring
  rw [H,intervalIntegral.integral_comp_mul_left _ r0.ne']
  simp [primitive]

private theorem continuous_density {θ:ℝ} (θ0:0<θ) (θπ:θ<π) :
    ContinuousOn (density θ) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold density
  exact (continuousAt_const.mul (continuousAt_log hx.ne')).div (by unfold D;fun_prop) (dpos θ0 θπ x).ne'

theorem interval_density {θ:ℝ} (θ0:0<θ) (θπ:θ<π) (a b:ℝ) :
    IntervalIntegrable (density θ) volume a b := by
  have C : Continuous (fun x:ℝ ↦ (-2:ℝ)/D x θ) := by
    have CD : Continuous (fun x : ℝ ↦ D x θ) := by unfold D;fun_prop
    exact continuous_const.div CD (fun x ↦ (dpos θ0 θπ x).ne')
  have H := (intervalIntegral.intervalIntegrable_log' (a:=a) (b:=b)).continuousOn_mul C.continuousOn
  convert H using 1
  funext x;unfold density;change _=(-2/D x θ)*log x;ring

theorem primitive_inv {θ r:ℝ} (θ0:0<θ) (θπ:θ<π) (r1:1≤r) :
    primitive θ r = primitive θ r⁻¹ := by
  have positive : ∀ x ∈ uIcc 1 r, 0<x := by intro x hx;rw [uIcc_of_le r1] at hx;exact lt_of_lt_of_le zero_lt_one hx.1
  have subst := intervalIntegral.integral_comp_mul_deriv' (a:=1) (b:=r)
    (f:=fun x:ℝ ↦x⁻¹) (f':=fun x:ℝ ↦ -(x^2)⁻¹) (g:=density θ)
    (fun x hx ↦ hasDerivAt_inv (positive x hx).ne')
    ((continuousOn_id.pow 2).inv₀ (fun x hx ↦ pow_ne_zero _ (positive x hx).ne') |>.neg)
    ((continuous_density θ0 θπ).mono (by rintro _ ⟨x,hx,rfl⟩;exact inv_pos.mpr (positive x hx)))
  have E:(∫ x in 1..r,density θ x) = ∫ x in 1..r⁻¹,density θ x := by
    simpa only [inv_one] using (calc
        (∫ x in 1..r,density θ x) = ∫ x in 1..r,((density θ) ∘ (fun x:ℝ ↦ x⁻¹)) x * -(x^2)⁻¹ := by
          apply intervalIntegral.integral_congr
          intro x hx
          change density θ x=density θ x⁻¹ * -(x^2)⁻¹
          unfold density;rw [inv_d θ (positive x hx).ne',log_inv]
          field_simp [(positive x hx).ne',(dpos θ0 θπ x).ne'] <;> ring
        _ = _ := subst)
  unfold primitive
  rw [←intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=1) (c:=r) (interval_density θ0 θπ _ _) (interval_density θ0 θπ _ _),
      ←intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=1) (c:=r⁻¹) (interval_density θ0 θπ _ _) (interval_density θ0 θπ _ _),E]

theorem kelvin {θ r:ℝ} (θ0:0<θ) (θπ:θ<π) (r1:1≤r) :
    smallBox r θ = (r^2)⁻¹*smallBox r⁻¹ θ := by
  have P : 0<r := zero_lt_one.trans_le r1
  rw [scaled_param P,scaled_param (inv_pos.mpr P),primitive_inv θ0 θπ r1,inv_inv]
  field_simp

#print axioms kelvin
end AdS5CFT4.SUSY.BoxPeriod

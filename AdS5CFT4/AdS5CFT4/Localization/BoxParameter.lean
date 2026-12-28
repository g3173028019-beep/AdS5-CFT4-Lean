import AdS5CFT4.Localization.BoxAngular
import AdS5CFT4.Localization.BoxRadial
/-! # Euclidean scalar box in its real Feynman-parameter chart
For |z|=r<1 the massless box is -∫₀¹ dt log(r²t²)/|1-zt|².
The conical-angle integral uses the full sin²θ S³ weight. -/
open MeasureTheory Real Set Filter
noncomputable section
namespace AdS5CFT4.Localization.BoxParameter
open BoxAngular BoxRadial

abbrev angles : Measure ℝ := volume.restrict (Ioo 0 π)
def param (r θ t : ℝ) := 2*(-log r-log t)/D (r*t) θ
def smallBox (r θ : ℝ) := ∫ t,param r θ t ∂μ
def weight (r θ : ℝ) := r*sin θ^2/D r θ
def slice (r : ℝ) := ∫ θ,weight r θ*smallBox r θ ∂angles
def integrand (r θ t : ℝ) := weight r θ*param r θ t

theorem den_le {a r : ℝ} (a0 : 0≤a) (ar : a≤r) (r1 : r<1) (θ : ℝ) : (1-r)^2 ≤ D a θ := by
  have M := mul_le_mul_of_nonneg_left (cos_le_one θ) a0
  have T := pow_le_pow_left₀ (sub_nonneg.mpr r1.le) (show 1-r≤1-a by linarith) 2
  unfold D;linarith only [M,T]

theorem integrand_int {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) :
    Integrable (Function.uncurry (integrand r)) (angles.prod μ) := by
  let C := 2*r/(1-r)^4
  have I : Integrable (fun t : ℝ ↦ -log r-log t) μ := by
    have H := (int_log 0)
    have K := (integrable_const (-log r) (μ:=μ)).add H
    change Integrable (fun t ↦ -log r + logF 0 t) μ at K
    simpa only [logF,pow_zero,one_mul,sub_eq_add_neg] using K
  have H := (integrable_const C (μ:=angles)).mul_prod I
  apply H.mono' (by apply Measurable.aestronglyMeasurable;unfold Function.uncurry integrand weight param D;fun_prop)
  have h : ∀ᵐ t ∂μ,t∈Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have h₂ : ∀ᵐ u ∂angles.prod μ, u.2∈Ioo (0:ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae h
  filter_upwards [h₂] with u hu
  have T := hu.1;have R := hr.1
  have A : r*u.2 < r := by simpa using mul_lt_mul_of_pos_left hu.2 R
  have Q := den_le R.le le_rfl hr.2 u.1
  have V := den_le (mul_pos R T).le A.le hr.2 u.1
  have d := den_pos R.le hr.2 u.1
  have e := den_pos (mul_pos R T).le (A.trans hr.2) u.1
  have L : 0 ≤ -log r-log u.2 := by linarith [log_neg R hr.2,log_neg T hu.2]
  have h0 : 0<(1-r)^2 := sq_pos_of_pos (sub_pos.mpr hr.2)
  have Z : 0 ≤ integrand r u.1 u.2 := by unfold integrand weight param;positivity
  rw [Function.uncurry_apply_pair, norm_eq_abs,abs_of_nonneg Z]
  unfold integrand weight param
  calc _ = (2*r*(-log r-log u.2))*sin u.1^2/(D r u.1*D (r*u.2) u.1) := by ring
       _ ≤ (2*r*(-log r-log u.2))*1/((1-r)^2*(1-r)^2) := by
         gcongr
         · nlinarith only [sin_sq_add_cos_sq u.1, sq_nonneg (cos u.1)]
       _ = _ := by unfold C;ring

theorem slice_eq {r : ℝ} (hr : r∈Ioo (0:ℝ) 1) : slice r = π * ∫ t,radial (r,t) ∂μ := by
  have H (θ : ℝ) : weight r θ*smallBox r θ=∫ t,integrand r θ t ∂μ := by rw [smallBox,←integral_const_mul];rfl
  unfold slice;simp_rw [H];rw [integral_integral_swap (integrand_int hr),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have Q := mul_pos hr.1 ht.1
  have A : r*t<r := by simpa using mul_lt_mul_of_pos_left ht.2 hr.1
  have E (θ : ℝ) : integrand r θ t=2*r*(-log r-log t)*(sin θ^2/(D r θ*D (r*t) θ)) := by unfold integrand weight param;ring
  simp_rw [E,integral_const_mul]
  rw [angles,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le Real.pi_pos.le,
    BoxAngular.double Q.le A hr.2]
  have nz : 0 < 1-r*(r*t) := by nlinarith only [mul_lt_mul_of_pos_left (A.trans hr.2) hr.1, hr.2]
  unfold radial;dsimp;field_simp <;> ring

theorem radial_integrable : Integrable radial μ2 := by
  by_contra H
  have V := integral_radial
  rw [integral_undef H] at V
  have P : 0<MassKernel.moment 3 := by
    apply (MassKernel.sum_moment (by decide : 1<3)).tsum_pos (fun i ↦by have := MassKernel.p_pos i;positivity) 0
    norm_num [MassKernel.p]
  linarith

theorem folded : ∫ r,slice r ∂μ = 3*π/4*MassKernel.moment 3 := by
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono (fun _ h ↦slice_eq h)),
    integral_const_mul,←integral_prod _ radial_integrable,integral_radial];ring
#print axioms folded
end AdS5CFT4.Localization.BoxParameter

import AdS5CFT4.SUSY.LadderTwoRadial
import AdS5CFT4.SUSY.OneLoopIntegrated

/-! # Angular integration of any integrable ladder parameter numerator
No angular sign or smoothness assumption is made on the radial logarithmic
numerator. The sharp denominator integral is imported from the measured
one-loop computation. -/
open Set MeasureTheory Real
noncomputable section
namespace AdS5CFT4.SUSY.Ladder
open Localization.BoxAngular Localization.BoxParameter Localization.BoxRadial

def j (r:ℝ) (F:ℝ→ℝ) (θ t:ℝ) := weight r θ*(F t/D (r*t) θ)

theorem joint {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) (F:ℝ→ℝ) (m:Measurable F) (I:Integrable F μ) :
    Integrable (Function.uncurry (j r F)) (angles.prod μ) := by
  let C:=r/(1-r)^4
  have H:=(integrable_const C (μ:=angles)).mul_prod I.norm
  apply H.mono' (by unfold Function.uncurry j weight D;fun_prop)
  have h : ∀ᵐ u ∂angles.prod μ,u.2∈Ioo (0:ℝ) 1 := Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)
  filter_upwards [h] with u hu
  have R:=hr.1
  have T:=hu.1
  have A:r*u.2<r := by simpa using mul_lt_mul_of_pos_left hu.2 R
  have b:=den_le R.le le_rfl hr.2 u.1
  have c:=den_le (mul_pos R T).le A.le hr.2 u.1
  have d:=den_pos R.le hr.2 u.1
  have e:=den_pos (mul_pos R T).le (A.trans hr.2) u.1
  have b0:0<(1-r)^2:=sq_pos_of_pos (sub_pos.mpr hr.2)
  have w0:0≤weight r u.1 := by unfold weight;positivity
  change ‖weight r u.1*(F u.2/D (r*u.2) u.1)‖≤C*‖F u.2‖
  rw [norm_mul,norm_div,Real.norm_of_nonneg w0,Real.norm_of_nonneg e.le];unfold weight
  have A':sin u.1^2≤1 := by nlinarith only [sin_sq_add_cos_sq u.1,sq_nonneg (cos u.1)]
  calc _ = (r*‖F u.2‖)*sin u.1^2/(D r u.1*D (r*u.2) u.1) := by ring
       _ ≤ (r*‖F u.2‖)*1/((1-r)^2*(1-r)^2) := by gcongr
       _ = _ := by unfold C;ring

theorem reduce {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) (F:ℝ→ℝ) (m:Measurable F) (I:Integrable F μ) :
    (∫ θ,weight r θ*(∫ t,F t/D (r*t) θ ∂μ) ∂angles)=
        π/2*∫ t,r*F t/(1-r^2*t) ∂μ := by
  have E (θ:ℝ) : weight r θ * (∫ t,F t/D (r*t) θ ∂μ) = ∫ t,j r F θ t ∂μ := by
    rw [←integral_const_mul];rfl
  simp_rw [E]
  rw [integral_integral_swap (joint hr F m I),←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))] with t ht
  have A:r*t<r:=by simpa using mul_lt_mul_of_pos_left ht.2 hr.1
  have H (θ:ℝ) : j r F θ t = (r*F t)*(sin θ^2/(D r θ*D (r*t) θ)) := by unfold j weight;ring
  simp_rw [H,integral_const_mul]
  rw [angles,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le,double (mul_pos hr.1 ht.1).le A hr.2]
  field_simp <;> ring

def box₂ (r θ:ℝ) := ∫ t,numerator r t/D (r*t) θ ∂μ
def slice₂ (r:ℝ) := ∫ θ,weight r θ*box₂ r θ ∂angles

theorem numerator_int (r:ℝ) : Integrable (numerator r) μ := by
  let R:= -log r
  have A := (((mom_int 0 1).const_mul (2*R^2)).add ((mom_int 0 2).const_mul (3*R))).add (mom_int 0 3)
  apply A.congr;apply ae_of_all;intro t
  change 2*R^2*mom 0 1 t+3*R*mom 0 2 t+mom 0 3 t=numerator r t
  unfold R mom numerator;ring

theorem l2_slice {r:ℝ} (hr:r∈Ioo (0:ℝ) 1) :
    slice₂ r=π/2*∫ t,radial₂ (r,t) ∂μ := reduce hr (numerator r) (by unfold numerator;fun_prop) (numerator_int r)

theorem pos_ζ : 0<Localization.MassKernel.moment 5 := by
  apply (Localization.MassKernel.sum_moment (by decide : 1<5)).tsum_pos (fun i↦by have:=Localization.MassKernel.p_pos i;positivity) 0
  norm_num [Localization.MassKernel.p]

theorem lower_fold : ∫ r,slice₂ r ∂μ = (5*π/2)*Localization.MassKernel.moment 5 := by
  have I:Integrable radial₂ μ2 := by
    by_contra bad
    have h:=two_radial
    rw [integral_undef bad] at h;linarith only [h,pos_ζ]
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) measurableSet_Ioo).mono (fun _ h↦l2_slice h)),integral_const_mul,
      ←integral_prod _ I,two_radial];ring

#print axioms lower_fold
end AdS5CFT4.SUSY.Ladder

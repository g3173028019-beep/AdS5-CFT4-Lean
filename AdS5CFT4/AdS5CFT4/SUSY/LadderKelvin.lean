import AdS5CFT4.SUSY.LadderAngularFold

/-! # Full radial period of the crossed two-loop spacetime ladder
For s=rt its UD numerator is (−log s)[(log s)²−(log r)²]. The r dependence
is even in log r and the integration density is odd under s→1/s. Hence the
same parameter formula itself supplies the exterior, before integrating.
-/
open Real Set MeasureTheory
open scoped Interval
noncomputable section
namespace AdS5CFT4.SUSY.Ladder
open Localization.BoxAngular Localization.BoxParameter Localization.BoxRadial BoxPeriod

def oddNum (A x:ℝ) := (-x)*(x^2-A)
def dens₂ (A θ x:ℝ) := oddNum A (log x)/D x θ
def prim₂ (A θ r:ℝ) := ∫ x in 0..r,dens₂ A θ x

theorem numerator_scale {r t:ℝ} (r0:r≠0) (t0:t≠0) :
    numerator r t = oddNum ((log r)^2) (log (r*t)) := by unfold numerator oddNum;rw [log_mul r0 t0];ring

theorem scale₂ {r:ℝ} (r0:0<r) (θ:ℝ) :
    box₂ r θ=r⁻¹*prim₂ ((log r)^2) θ r := by
  rw [box₂,μ,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
  have H : (∫ t in (0:ℝ)..1,numerator r t/D (r*t) θ) = ∫ t in (0:ℝ)..1,dens₂ ((log r)^2) θ (r*t) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht;change numerator r t / _= _
    rw [numerator_scale r0.ne' ht.1.ne'];rfl
  rw [H,intervalIntegral.integral_comp_mul_left _ r0.ne'];simp [prim₂]

private theorem dens_cont (A:ℝ) {θ:ℝ} (θ0:0<θ) (θπ:θ<π) :
    ContinuousOn (dens₂ A θ) (Ioi 0) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold dens₂ oddNum
  have L:=continuousAt_log (ne_of_gt (mem_Ioi.mp hx))
  exact (L.neg.mul (L.pow 2 |>.sub continuousAt_const)).div (by unfold D;fun_prop) (dpos θ0 θπ x).ne'

private theorem dens_interior (A:ℝ) {θ:ℝ} (θ0:0<θ) (θπ:θ<π) : IntervalIntegrable (dens₂ A θ) volume 0 1 := by
  have X:Integrable (fun t↦oddNum A (log t)) μ := by
    apply ((mom_int 0 3).sub ((mom_int 0 1).const_mul A)).congr
    apply ae_of_all;intro t;change mom 0 3 t-A*mom 0 1 t=oddNum A (log t)
    unfold mom oddNum;ring
  have C : Continuous (fun t:ℝ ↦(D t θ)⁻¹) := by
    have H : Continuous (fun t:ℝ↦D t θ) := by unfold D;fun_prop
    exact H.inv₀ (fun t↦(dpos θ0 θπ t).ne')
  rw [μ,restrict_Ioo_eq_restrict_Ioc] at X
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr X).mul_continuousOn C.continuousOn

theorem prim_invert (A:ℝ) {θ r:ℝ} (θ0:0<θ) (θπ:θ<π) (r1:1≤r) :
    prim₂ A θ r=prim₂ A θ r⁻¹ := by
  have P:0<r:=zero_lt_one.trans_le r1
  have positive : ∀x∈uIcc 1 r,0<x := by intro x hx;rw [uIcc_of_le r1] at hx;exact zero_lt_one.trans_le hx.1
  have sub := intervalIntegral.integral_comp_mul_deriv' (a:=1) (b:=r)
    (f:=fun x:ℝ↦x⁻¹) (f':=fun x:ℝ↦-(x^2)⁻¹) (g:=dens₂ A θ)
    (fun x hx↦hasDerivAt_inv (positive x hx).ne')
    ((continuousOn_id.pow 2).inv₀ (fun x hx↦pow_ne_zero _ (positive x hx).ne') |>.neg)
    ((dens_cont A θ0 θπ).mono (by rintro _ ⟨x,hx,rfl⟩;exact inv_pos.mpr (positive x hx)))
  have E:(∫ x in 1..r,dens₂ A θ x)=∫ x in 1..r⁻¹,dens₂ A θ x := by
    simpa only [inv_one] using (calc
      (∫ x in 1..r,dens₂ A θ x)=∫ x in 1..r,(dens₂ A θ ∘ (fun x:ℝ↦x⁻¹)) x * -(x^2)⁻¹ := by
        apply intervalIntegral.integral_congr;intro x hx
        change dens₂ A θ x=dens₂ A θ x⁻¹ * -(x^2)⁻¹
        unfold dens₂ oddNum;rw [inv_d θ (positive x hx).ne',log_inv]
        field_simp [(positive x hx).ne',(dpos θ0 θπ x).ne'] <;> ring
      _ = _ := sub)
  have H (q:ℝ) (q0:0<q):IntervalIntegrable (dens₂ A θ) volume 1 q := by
    apply ContinuousOn.intervalIntegrable
    apply (dens_cont A θ0 θπ).mono
    intro x hx;exact (lt_min zero_lt_one q0).trans_le hx.1
  unfold prim₂
  rw [←intervalIntegral.integral_add_adjacent_intervals (dens_interior A θ0 θπ) (H r P),
      ←intervalIntegral.integral_add_adjacent_intervals (dens_interior A θ0 θπ) (H r⁻¹ (inv_pos.mpr P)),E]

theorem kelvin₂ {θ r:ℝ} (θ0:0<θ) (θπ:θ<π) (r1:1≤r) :
    box₂ r θ=(r^2)⁻¹*box₂ r⁻¹ θ := by
  have P:0<r:=zero_lt_one.trans_le r1
  rw [scale₂ P,scale₂ (inv_pos.mpr P),log_inv,neg_sq,inv_inv,prim_invert _ θ0 θπ r1];field_simp

theorem slice₂_inv {r:ℝ} (h:1≤r) : slice₂ r=(r^2)⁻¹*slice₂ r⁻¹ := by
  rw [slice₂,slice₂,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo;intro θ hθ
  change weight r θ*box₂ r θ=(r^2)⁻¹*(weight r⁻¹ θ*box₂ r⁻¹ θ)
  rw [kelvin₂ hθ.1 hθ.2 h,weight_inv (zero_lt_one.trans_le h).ne'];ring

#print axioms kelvin₂
end AdS5CFT4.SUSY.Ladder

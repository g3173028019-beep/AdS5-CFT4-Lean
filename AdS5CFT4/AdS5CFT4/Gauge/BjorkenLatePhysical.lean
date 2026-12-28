import AdS5CFT4.Gauge.BjorkenThermal
import AdS5CFT4.Gauge.BjorkenLateODE
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! Pull the actual regular late-clock solution back to the physical
proper time. The true nonlinear temperature equation holds at all
sufficiently late proper times, with a rigorous second coefficient in
the τ^(-2/3) expansion of τ^(1/3)T. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real Set Filter
open scoped Topology
def root3 (τ:ℝ):ℝ:=τ^(1/3:ℝ)
def lateClock (τ:ℝ):ℝ:=1/(root3 τ)^2
def lateTemperature (Y:ℝ→ℝ) (τ:ℝ):ℝ:=Y (lateClock τ)/root3 τ
theorem root3_pos {τ:ℝ} (h:0<τ):0<root3 τ:=Real.rpow_pos_of_pos h _
theorem root3_cube {τ:ℝ} (h:0<τ):(root3 τ)^3=τ:=by
  unfold root3
  rw [←Real.rpow_mul_natCast h.le,show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
theorem root3_d {τ:ℝ} (h:0<τ):HasDerivAt root3 (root3 τ/(3*τ)) τ:=by
  unfold root3
  apply (Real.hasDerivAt_rpow_const (p:=1/3) (Or.inl h.ne')).congr_deriv
  rw [Real.rpow_sub h,Real.rpow_one];ring
theorem lateClock_pos {τ:ℝ} (h:0<τ):0<lateClock τ:=by unfold lateClock;positivity [root3_pos h]
theorem lateClock_d {τ:ℝ} (h:0<τ):HasDerivAt lateClock (-2/(3*τ*(root3 τ)^2)) τ:=by
  unfold lateClock
  apply ((hasDerivAt_const τ (1:ℝ)).fun_div ((root3_d h).pow 2) (pow_ne_zero _ (root3_pos h).ne')).congr_deriv
  simp only [Pi.pow_apply];field_simp [h.ne',(root3_pos h).ne'] <;>ring
theorem late_temperature_row {Y:ℝ→ℝ} {τ:ℝ} (h:0<τ) (yp:0<Y (lateClock τ))
    (D:HasDerivAt Y (lateRHS (lateClock τ) (Y (lateClock τ))) (lateClock τ)):
    HasDerivAt (lateTemperature Y) (temperatureRow τ (lateTemperature Y τ)) τ:=by
  have A:=D.comp τ (lateClock_d h)
  apply (A.fun_div (root3_d h) (root3_pos h).ne').congr_deriv
  unfold lateTemperature lateRHS temperatureRow lateA lateB
  let r:=root3 τ
  let y:=Y (lateClock τ)
  have rp:0<r:=root3_pos h
  have yp0:0<y:=yp
  have C:r^3=τ:=root3_cube h
  change ((-(1/(6*Real.pi))-(1-Real.log 2)/(18*Real.pi^2)*(1/r^2)/y)*(-2/(3*τ*r^2))*r-y*(r/(3*τ)))/r^2 =
    -(y/r)/(3*τ)+1/(9*Real.pi*τ^2)+(1-Real.log 2)/(27*Real.pi^2*(y/r)*τ^3)
  rw [←C]
  field_simp [rp.ne',yp0.ne',Real.pi_ne_zero] <;>ring
theorem lateClock_limit : Tendsto lateClock atTop (𝓝[>] (0:ℝ)):=by
  have A:=tendsto_rpow_atTop (show (0:ℝ)<1/3 by norm_num)
  have B:Tendsto lateClock atTop (𝓝 (0:ℝ)):=by
    have T:Tendsto (fun τ:ℝ=>root3 τ) atTop atTop:=A
    have Q: Tendsto (fun τ:ℝ=>(root3 τ)^2) atTop atTop:=T.atTop_pow₀ (by norm_num)
    change Tendsto (fun τ:ℝ=>1/(root3 τ)^2) atTop (𝓝 (0:ℝ))
    simpa only [one_div,Pi.inv_def] using Q.inv_tendsto_atTop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨B,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with τ h
  exact lateClock_pos h
theorem physical_late_exists {L:ℝ} (h:0<L):
    ∃Y:ℝ→ℝ,Y 0=L ∧
      (∀ᶠ τ in atTop,0<lateTemperature Y τ ∧ HasDerivAt (lateTemperature Y) (temperatureRow τ (lateTemperature Y τ)) τ) ∧
      Tendsto (fun τ:ℝ=>root3 τ*lateTemperature Y τ) atTop (𝓝 L) ∧
      Tendsto (fun τ:ℝ=>(root3 τ*lateTemperature Y τ-L+lateA*lateClock τ)/(lateClock τ)^2) atTop
        (𝓝 (-(1-Real.log 2)/(36*Real.pi^2*L))):=by
  obtain ⟨Y,Y0,δ,dp,D⟩:=late_solution_exists h
  have C:Tendsto Y (𝓝[>] (0:ℝ)) (𝓝 L):=by
    have A:=(late_first_coefficient Y0 dp D).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [Y0] at A;exact A
  have A:∀ᶠ τ:ℝ in atTop,lateClock τ∈Ioo (-δ) δ:=
    ((lateClock_limit.mono_right nhdsWithin_le_nhds).eventually (Ioo_mem_nhds (by linarith) dp))
  refine ⟨Y,Y0,?_,?_,?_⟩
  · filter_upwards [A,eventually_gt_atTop (0:ℝ)] with τ hx ht
    have H:=D (lateClock τ) hx
    exact ⟨div_pos H.1 (root3_pos ht),late_temperature_row ht H.1 H.2⟩
  · apply (C.comp lateClock_limit).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
    unfold lateTemperature;field_simp [(root3_pos hτ).ne'] <;>rfl
  · apply ((late_second_coefficient h Y0 dp D).comp lateClock_limit).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with τ hτ
    have E:root3 τ*lateTemperature Y τ=Y (lateClock τ):=by unfold lateTemperature;field_simp [(root3_pos hτ).ne']
    rw [E];rfl
#print axioms late_temperature_row
#print axioms physical_late_exists
end AdS5CFT4.Gauge.Bjorken

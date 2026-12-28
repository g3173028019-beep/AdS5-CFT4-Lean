import AdS5CFT4.Moduli.CoulombThermalHolonomyTrace
import AdS5CFT4.Moduli.D3ThermalProbeWeakGas
/-! Genuine thermodynamic radial momentum integral for one separated
massive color direction in a fixed flat Cartan holonomy. Absolute
convergence for every β,m>0, not only βm large. The upper pressure
is attained precisely at trivial relative phase and is strictly
larger than any nontrivial phase. This compares the Gaussian fixed
background free energies, not the full holonomy path integral. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion.Holonomy
open Real Complex Set MeasureTheory
open ThermalProbe.Weak
open scoped BigOperators

theorem log_absolute_bound(r u:ℝ)(hr:0≤r)(h:r<1)
    (lo:1-r≤u)(hi:u≤1+r):|Real.log u|≤r/(1-r):=by
  have up:0<u:=by linarith
  have rp:0<1-r:=by linarith
  have N:0≤r/(1-r):=div_nonneg hr rp.le
  have E:r≤r/(1-r):=by
    apply (le_div_iff₀ rp).mpr
    nlinarith [sq_nonneg r]
  have L:=Real.log_le_sub_one_of_pos up
  have I:=Real.log_le_sub_one_of_pos (inv_pos.mpr up)
  rw [Real.log_inv] at I
  have J:u⁻¹≤(1-r)⁻¹:=by exact inv_anti₀ rp lo
  have Q:(1-r)⁻¹-1=r/(1-r):=by field_simp;ring
  rw [abs_le]
  exact ⟨by linarith [show -Real.log u≤r/(1-r) by linarith],
    by linarith⟩

theorem phase_norm_bounds(r θ:ℝ)(hr:0≤r):
    1-r≤‖1+fugacity r θ‖ ∧ ‖1+fugacity r θ‖≤1+r ∧
      1-r≤‖1-fugacity r θ‖ ∧ ‖1-fugacity r θ‖≤1+r:=by
  let z:=fugacity r θ
  have Z:‖z‖=r:=fugacity_norm r θ hr
  have A:=norm_sub_norm_le (1:ℂ) (-z)
  have B:=norm_sub_norm_le (1:ℂ) z
  have C:=norm_add_le (1:ℂ) z
  have D:=norm_sub_le (1:ℂ) z
  simp only [norm_one,norm_neg,Z,sub_neg_eq_add] at A B C D
  exact ⟨A,C,B,D⟩

theorem thermalGain_absolute(r θ:ℝ)(hr:0≤r)(h:r<1):
    |thermalGain r θ|≤2*r/(1-r):=by
  obtain ⟨A,B,C,D⟩:=phase_norm_bounds r θ hr
  have E:=log_absolute_bound r _ hr h A B
  have F:=log_absolute_bound r _ hr h C D
  unfold thermalGain
  calc
    _≤|Real.log ‖1+fugacity r θ‖|+|Real.log ‖1-fugacity r θ‖|:=by
      simpa [sub_eq_add_neg] using abs_add_le (Real.log ‖1+fugacity r θ‖) (-Real.log ‖1-fugacity r θ‖)
    _≤r/(1-r)+r/(1-r):=add_le_add E F
    _=_:=by ring

def radialHol(β m θ p:ℝ):ℝ:=p^2*(8*thermalGain (boltz β m p) θ)
def holPressure(β m θ:ℝ):ℝ:=1/(2*Real.pi^2*β)*∫p in Ioi (0:ℝ),radialHol β m θ p

def holEnvelope(β m p:ℝ):ℝ:=
    (16*Real.exp (-β*m/2)/(1-Real.exp (-β*m)))*(p^2*Real.exp (-(β/2)*p))

theorem boltz_pos_lt_one{β m p:ℝ}(hb:0<β)(hm:0<m)(hp:0≤p):
    0<boltz β m p ∧ boltz β m p<1:=by
  have A: m≤energy m p:=(energy_bounds hm.le hp).1
  have B:0<β*energy m p:=mul_pos hb (hm.trans_le A)
  unfold boltz
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩

theorem actual_radial_bound{β m p:ℝ}(θ:ℝ)(hb:0<β)(hm:0<m)(hp:0≤p):
    |radialHol β m θ p|≤holEnvelope β m p:=by
  obtain ⟨A,_,B⟩:=energy_bounds hm.le hp
  obtain ⟨qp,qh⟩:=boltz_pos_lt_one hb hm hp
  have E:boltz β m p≤Real.exp (-β*m):=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left A hb.le])
  have F:boltz β m p≤Real.exp (-β*m/2)*Real.exp (-(β/2)*p):=by
    unfold boltz
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left B hb.le]
  have r0:0<1-Real.exp (-β*m):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hm))
  have H:=thermalGain_absolute (boltz β m p) θ qp.le qh
  unfold radialHol holEnvelope
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg p),abs_of_nonneg (by norm_num:0≤(8:ℝ))]
  calc
    _≤p^2*(8*(2*boltz β m p/(1-boltz β m p))):=by gcongr
    _≤p^2*(8*(2*(Real.exp (-β*m/2)*Real.exp (-(β/2)*p))/(1-Real.exp (-β*m)))):=by
      gcongr
    _=_:=by ring

theorem holEnvelope_integrable{β:ℝ}(hb:0<β)(m:ℝ):
    IntegrableOn (holEnvelope β m) (Ioi 0):=by
  have A:IntegrableOn (fun p:ℝ=>p^2*Real.exp (-(β/2)*p)) (Ioi 0):=by
    apply Integrable.of_integral_ne_zero
    rw [exp_radial_integral hb]
    positivity
  exact A.const_mul _

theorem actual_hol_pressure_integrable{β m:ℝ}(θ:ℝ)(hb:0<β)(hm:0<m):
    IntegrableOn (radialHol β m θ) (Ioi 0):=by
  have M:Measurable (radialHol β m θ):=by
    unfold radialHol thermalGain boltz energy fugacity
    fun_prop
  apply (holEnvelope_integrable hb m).mono' M.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  rw [Real.norm_eq_abs]
  exact actual_radial_bound θ hb hm hp.le

theorem actual_radial_hol_max{β m p:ℝ}(θ:ℝ)(hb:0<β)(hm:0<m)(hp:0≤p):
    radialHol β m θ p≤radialHol β m 0 p:=by
  obtain ⟨qp,qh⟩:=boltz_pos_lt_one hb hm hp
  unfold radialHol
  gcongr
  exact actual_thermal_holonomy_max _ _ qp.le qh

theorem actual_radial_hol_strict{β m p:ℝ}(θ:ℝ)(hb:0<β)(hm:0<m)(hp:0<p)(hc:Real.cos θ<1):
    radialHol β m θ p<radialHol β m 0 p:=by
  obtain ⟨qp,qh⟩:=boltz_pos_lt_one hb hm hp.le
  unfold radialHol
  gcongr
  exact actual_thermal_holonomy_strict _ _ qp qh hc

theorem actual_integrated_hol_max{β m:ℝ}(θ:ℝ)(hb:0<β)(hm:0<m):
    holPressure β m θ≤holPressure β m 0:=by
  unfold holPressure
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono_ae (actual_hol_pressure_integrable θ hb hm) (actual_hol_pressure_integrable 0 hb hm)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  exact actual_radial_hol_max θ hb hm hp.le

theorem actual_integrated_hol_strict{β m:ℝ}(θ:ℝ)(hb:0<β)(hm:0<m)(hc:Real.cos θ<1):
    holPressure β m θ<holPressure β m 0:=by
  unfold holPressure
  apply mul_lt_mul_of_pos_left _ (by positivity)
  rw [←sub_pos,←integral_sub (actual_hol_pressure_integrable 0 hb hm) (actual_hol_pressure_integrable θ hb hm)]
  apply (integral_pos_iff_support_of_nonneg_ae _ ((actual_hol_pressure_integrable 0 hb hm).sub
      (actual_hol_pressure_integrable θ hb hm))).mpr
  · have A:Ioo (1:ℝ) 2⊆Function.support (fun p=>radialHol β m 0 p-radialHol β m θ p):=by
      intro p hp
      exact (sub_pos.mpr (actual_radial_hol_strict θ hb hm (zero_lt_one.trans hp.1) hc)).ne'
    have V:0<volume.restrict (Ioi (0:ℝ)) (Ioo (1:ℝ) 2):=by
      have Q:Ioo (1:ℝ) 2∩Ioi 0=Ioo 1 2:=inter_eq_left.mpr
        (fun t (ht:t∈Ioo (1:ℝ) 2)=>zero_lt_one.trans ht.1)
      rw [Measure.restrict_apply measurableSet_Ioo,Q,Real.volume_Ioo]
      norm_num
    exact V.trans_le (measure_mono A)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    exact sub_nonneg.mpr (actual_radial_hol_max θ hb hm hp.le)

#print axioms actual_radial_bound
#print axioms actual_hol_pressure_integrable
#print axioms actual_integrated_hol_strict
end AdS5CFT4.Moduli.CoulombFermion.Holonomy

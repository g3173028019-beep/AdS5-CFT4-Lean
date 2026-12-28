import AdS5CFT4.Perturbative.IIBCutAngularMeasure

/-! For the IIB two-supergravity-tree cut, collinear poles occur at
c=±1. The actual nine-spatial-momentum angular measure makes both
single and double poles absolutely integrable. This is independently
measured S⁸ geometry, not a regulator assigned to a divergent integral. -/
noncomputable section
namespace AdS5CFT4.Perturbative.IIBCut
open MeasureTheory Set Filter Metric Real
open AdS5CFT4.Moduli.Localized (Ambient9 Sphere8 sphere8Measure)
open scoped ENNReal RealInnerProductSpace

local instance : IsFiniteMeasure sphere8Measure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure Ambient9).toSphere))

theorem area7_real:area7.toReal=π^4/3:=by
  change ((volume:Measure E8).toSphere).real univ=π^4/3
  rw [Measure.toSphere_real_apply_univ,Measure.real,InnerProductSpace.volume_ball_of_dim_even
    (show Module.finrank ℝ E8=2*4 by simp [E8]) _ _]
  norm_num [E8,Nat.factorial,ENNReal.toReal_ofReal (by positivity:0≤π^4/24)]
  <;>ring

theorem area7_exact:area7=ENNReal.ofReal (π^4/3):=by
  rw [←ENNReal.ofReal_toReal area7_finite,area7_real]

def polePower(n:ℕ)(c:ℝ):ℝ≥0∞:=ENNReal.ofReal ((1-c^2)⁻¹^n)
theorem polePower_meas(n:ℕ):Measurable (polePower n):=by
  unfold polePower
  have M:Measurable (fun c:ℝ=>(1-c^2)⁻¹):=(measurable_const.sub (measurable_id.pow_const 2)).inv
  exact (M.pow_const n).ennreal_ofReal

theorem polePower_pull (n:ℕ)(hn:n≤3){θ:ℝ}(hθ:θ∈Ioo (0:ℝ) π):
    ENNReal.ofReal (sin θ^7)*polePower n (cos θ)=ENNReal.ofReal (sin θ^(7-2*n)):=by
  have sp:0<sin θ:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have H:1-cos θ^2=sin θ^2:=by linarith [sin_sq_add_cos_sq θ]
  unfold polePower
  rw [H,←ENNReal.ofReal_mul (pow_nonneg sp.le 7),inv_pow,←pow_mul]
  congr 1
  have E:7-2*n+2*n=7:=by omega
  rw [←E,pow_add]
  field_simp [sp.ne']
  <;> (congr 1 <;>omega)

theorem sinMoment_exact(n:ℕ)(c:ℝ)(h:(∫θ in (0:ℝ)..π,sin θ^n)=c):
    (∫⁻θ in Ioo (0:ℝ) π,ENNReal.ofReal (sin θ^n))=ENNReal.ofReal c:=by
  have I:IntegrableOn (fun θ:ℝ=>sin θ^n) (Ioo 0 π):=
    ((continuous_sin.pow n).intervalIntegrable 0 π).1.mono_set Ioo_subset_Ioc_self
  rw [←ofReal_integral_eq_lintegral_ofReal I
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun θ hθ=>pow_nonneg
      (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le _)),
    ←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le pi_pos.le,h]

theorem angle_polePower {u:Ambient9}(hu:‖u‖=1)(n:ℕ)(hn:n≤3)(c:ℝ)
    (hc:(∫θ in (0:ℝ)..π,sin θ^(7-2*n))=c):
    (∫⁻ω:Sphere8,polePower n (inner ℝ u ω.val) ∂sphere8Measure)=
      ENNReal.ofReal (π^4/3)*ENNReal.ofReal c:=by
  rw [actual_sphere_angular_measure u hu _ (polePower_meas n),area7_exact]
  congr 1
  unfold angularMoment
  rw [←sinMoment_exact _ _ hc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact polePower_pull n hn hθ

theorem single_pole_exact {u:Ambient9}(hu:‖u‖=1):
    (∫⁻ω:Sphere8,polePower 1 (inner ℝ u ω.val) ∂sphere8Measure)=ENNReal.ofReal (16*π^4/45):=by
  have E:(∫θ in (0:ℝ)..π,sin θ^(7-2*1:ℕ))=16/15:=by
    rw [show (7-2*1:ℕ)=2*2+1 by decide,integral_sin_pow_odd]
    norm_num [Finset.prod_range_succ]
  rw [angle_polePower hu 1 (by decide) _ E,←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

theorem double_pole_exact {u:Ambient9}(hu:‖u‖=1):
    (∫⁻ω:Sphere8,polePower 2 (inner ℝ u ω.val) ∂sphere8Measure)=ENNReal.ofReal (4*π^4/9):=by
  have E:(∫θ in (0:ℝ)..π,sin θ^(7-2*2:ℕ))=4/3:=by
    rw [show (7-2*2:ℕ)=2*1+1 by decide,integral_sin_pow_odd]
    norm_num [Finset.prod_range_succ]
  rw [angle_polePower hu 2 (by decide) _ E,←ENNReal.ofReal_mul (by positivity)]
  congr 1;ring

theorem pole_null {u:Ambient9}(hu:‖u‖=1):
    sphere8Measure {ω:Sphere8|(inner ℝ u ω.val)^2=1}=0:=by
  let P:Set ℝ:={c|c^2=1}
  have mP:MeasurableSet P:=(isClosed_eq (continuous_id.pow 2) continuous_const).measurableSet
  let f:ℝ→ℝ≥0∞:=P.indicator (fun _=>1)
  have fm:Measurable f:=measurable_const.indicator mP
  have E:=actual_sphere_angular_measure u hu f fm
  have f0:(angularMoment f)=0:=by
    unfold angularMoment
    rw [←lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have h:cos θ ∉ P:=by
      change ¬cos θ^2=1
      have S:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      nlinarith [sin_sq_add_cos_sq θ]
    simp [f,indicator_of_notMem h]
  rw [f0,mul_zero] at E
  have C:Measurable (fun ω:Sphere8=>inner ℝ u ω.val):=
    (innerSL ℝ u).continuous.measurable.comp measurable_subtype_coe
  have e:(fun ω:Sphere8=>f (inner ℝ u ω.val))=
      ({ω:Sphere8|(inner ℝ u ω.val)^2=1}:Set Sphere8).indicator (fun _=>1):=by
    ext ω
    by_cases h:(inner ℝ u ω.val)^2=1
    · have hp:inner ℝ u ω.val∈P:=h
      have hw:ω∈({ω:Sphere8|(inner ℝ u ω.val)^2=1}:Set Sphere8):=h
      dsimp only [f]
      rw [indicator_of_mem hp,indicator_of_mem hw]
    · have hp:inner ℝ u ω.val∉P:=h
      have hw:ω∉({ω:Sphere8|(inner ℝ u ω.val)^2=1}:Set Sphere8):=h
      dsimp only [f]
      rw [indicator_of_notMem hp,indicator_of_notMem hw]
  have M:MeasurableSet {ω:Sphere8|(inner ℝ u ω.val)^2=1}:=C mP
  rw [e,lintegral_indicator M,lintegral_const,one_mul,Measure.restrict_apply_univ] at E
  exact E

theorem pole_den_pos_ae {u:Ambient9}(hu:‖u‖=1):
    ∀ᵐ ω:Sphere8 ∂sphere8Measure,0<1-(inner ℝ u ω.val)^2:=by
  have E:∀ᵐ ω:Sphere8 ∂sphere8Measure,(inner ℝ u ω.val)^2≠1:=by
    apply ae_iff.mpr
    simpa only [not_ne_iff] using pole_null hu
  filter_upwards [E] with ω h
  have b:=abs_real_inner_le_norm u ω.val
  rw [hu,mem_sphere_zero_iff_norm.mp ω.property,one_mul] at b
  have L: (inner ℝ u ω.val)^2≤1:=by
    rw [←sq_abs (inner ℝ u ω.val)]
    nlinarith [abs_nonneg (inner ℝ u ω.val)]
  exact sub_pos.mpr (lt_of_le_of_ne L h)

#print axioms single_pole_exact
#print axioms double_pole_exact
#print axioms pole_null
#print axioms pole_den_pos_ae
end AdS5CFT4.Perturbative.IIBCut

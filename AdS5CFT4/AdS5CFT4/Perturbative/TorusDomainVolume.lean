import AdS5CFT4.Perturbative.TorusDomainGeometry
import AdS5CFT4.Localization.IIBR4Constant
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual finite measure of the complete genus-one fundamental
domain, evaluated by Tonelli, the height integral, and the
arcsine primitive. The independently supplied physical
unitarity normalization 2π (D'Hoker–Green, 1906.01652 Eq.2.11)
is applied only after the integral evaluation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real MeasureTheory Set
open scoped UpperHalfPlane NNReal ENNReal

theorem imWeight_measurable:Measurable imWeight:=by
  unfold imWeight
  fun_prop

theorem fd_height_slices:
    (volume:Measure ℍ) ModularGroup.fd=∫⁻x:ℝ in base,ENNReal.ofReal (1/height x):=by
  rw [fd_actual_area,←lintegral_indicator region_measurable]
  have M:Measurable (region.indicator (fun p:ℝ×ℝ=>imWeight p.2)):=
    (imWeight_measurable.comp measurable_snd).indicator region_measurable
  change (∫⁻ p:ℝ×ℝ,region.indicator (fun p:ℝ×ℝ=>imWeight p.2) p ∂((volume:Measure ℝ).prod volume))=_
  rw [lintegral_prod _ M.aemeasurable]
  have J(x:ℝ):(∫⁻y:ℝ,region.indicator (fun p:ℝ×ℝ=>imWeight p.2) (x,y))=
      base.indicator (fun x=>ENNReal.ofReal (1/height x)) x:=by
    by_cases hx:x∈base
    · rw [indicator_of_mem hx]
      have E(y:ℝ):region.indicator (fun p:ℝ×ℝ=>imWeight p.2) (x,y)=
          (Ici (height x)).indicator imWeight y:=by
        by_cases hy:height x≤y <;> simp [region,indicator,hx,hy]
      simp_rw [E]
      rw [lintegral_indicator measurableSet_Ici,height_integral _ (base_height_pos hx)]
    · rw [indicator_of_notMem hx]
      have E(y:ℝ):region.indicator (fun p:ℝ×ℝ=>imWeight p.2) (x,y)=0:=by simp [region,indicator,hx]
      simp_rw [E,lintegral_zero]
  simp_rw [J]
  rw [lintegral_indicator (show MeasurableSet base from measurableSet_Icc)]

theorem actual_height_mass:
    ∫ x:ℝ in base,1/height x=π/3:=by
  have C:ContinuousOn (fun x:ℝ=>1/height x) base:=
    continuousOn_const.div (by fun_prop) fun x hx=>(base_height_pos hx).ne'
  have I:IntervalIntegrable (fun x:ℝ=>1/height x) volume (-(1/2)) (1/2):=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact C
  have E:(∫ x:ℝ in base,1/height x)=(∫x in (-(1/2):ℝ)..(1/2),1/height x):=by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_congr_set Ioc_ae_eq_Icc.symm
  rw [E,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=arcsin) (f':=fun x=>1/height x) ?_ I]
  · rw [arcsin_neg,←sin_pi_div_six,arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]
    ring
  · rw [uIcc_of_le (by norm_num)]
    intro x hx
    exact hasDerivAt_arcsin (by have:=hx.1;linarith) (by have:=hx.2;linarith)

theorem fd_volume_exact:
    (volume:Measure ℍ) ModularGroup.fd=ENNReal.ofReal (π/3):=by
  rw [fd_height_slices]
  have C:ContinuousOn (fun x:ℝ=>1/height x) base:=
    continuousOn_const.div (by fun_prop) fun x hx=>(base_height_pos hx).ne'
  have I:IntegrableOn (fun x:ℝ=>1/height x) base:=C.integrableOn_compact (μ:=volume) (show IsCompact base from isCompact_Icc)
  have N:0≤ᵐ[volume.restrict base] (fun x=>1/height x):=by
    exact ae_of_all _ (fun x=>by unfold height;positivity)
  rw [←ofReal_integral_eq_lintegral_ofReal I N,actual_height_mass]

theorem fd_finite: (volume:Measure ℍ) ModularGroup.fd<⊤:=by
  rw [fd_volume_exact]
  exact ENNReal.ofReal_lt_top

theorem independent_zeta_two:
    AdS5CFT4.Localization.IIBR4Constant.zeta 2=π^2/6:=by
  unfold AdS5CFT4.Localization.IIBR4Constant.zeta
  rw [tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>1/(n:ℝ)^2)]
  have Z:=hasSum_zeta_two.tsum_eq
  rw [tsum_eq_zero_add' (by exact (summable_nat_add_iff 1).2 hasSum_zeta_two.summable)] at Z
  simpa using Z

def oneLoopR4:ℝ:=2*π*((volume:Measure ℍ) ModularGroup.fd).toReal

theorem actual_oneLoop_R4:oneLoopR4=2*π^2/3:=by
  unfold oneLoopR4
  rw [fd_volume_exact,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem matches_charge_lattice:oneLoopR4=4*AdS5CFT4.Localization.IIBR4Constant.zeta 2:=by
  rw [actual_oneLoop_R4,independent_zeta_two]
  ring
#print axioms fd_volume_exact
#print axioms actual_oneLoop_R4
#print axioms matches_charge_lattice
end AdS5CFT4.Perturbative.Torus

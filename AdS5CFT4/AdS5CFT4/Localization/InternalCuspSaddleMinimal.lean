import AdS5CFT4.Localization.InternalCuspSaddleMeasure
/-! Genuine fixed endpoint variation in the static AdS diameter graph
class. The conserved internal momentum gives a pointwise convex
calibration; integrating the original L¹ renormalized density proves
that the selected solution minimizes at its actual angle. -/
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace AdS5CFT4.Localization.InternalCusp

def profile(ℓ ρ:ℝ):ℝ:=∫x in 0..ρ,rate ℓ x
theorem profile_jet{ℓ:ℝ}(H:|ℓ| < 1)(ρ:ℝ):
    HasDerivAt (profile ℓ) (rate ℓ ρ) ρ:=by
  unfold profile
  exact intervalIntegral.integral_hasDerivAt_right ((rate_cont H).intervalIntegrable _ _)
    (rate_cont H).aestronglyMeasurable.stronglyMeasurableAtFilter (rate_cont H).continuousAt

theorem angle_cutoff(ℓ R:ℝ)(H:|ℓ| < 1):
    profile ℓ R-profile ℓ (-R)=∫ρ in -R..R,rate ℓ ρ:=by
  unfold profile
  rw [intervalIntegral.integral_symm (a:=(-R)) (b:=(0:ℝ)),sub_neg_eq_add]
  rw [add_comm,intervalIntegral.integral_add_adjacent_intervals
    ((rate_cont H).intervalIntegrable _ _) ((rate_cont H).intervalIntegrable _ _)]

theorem true_angle_limit{ℓ:ℝ}(H:|ℓ| < 1):
    Tendsto (fun R=>profile ℓ R-profile ℓ (-R)) atTop (𝓝 (angle ℓ)):=by
  simp_rw [angle_cutoff ℓ _ H]
  exact intervalIntegral_tendsto_integral (actual_rate_L1 H) tendsto_neg_atTop_atBot tendsto_id

theorem true_energy_limit{ℓ:ℝ}(H:|ℓ| < 1):
    Tendsto (fun R=>(∫ρ in -R..R,density ρ (rate ℓ ρ))-2*sinh R) atTop (𝓝 (reducedEnergy ℓ)):=by
  simp_rw [actual_finite_cutoff ℓ _ H]
  exact intervalIntegral_tendsto_integral (actual_renorm_L1 H) tendsto_neg_atTop_atBot tendsto_id

theorem actual_fixed_angle_minimal{ℓ:ℝ}(H:|ℓ| < 1)(b:ℝ→ℝ)
    (B:Integrable b)(M:Integrable (fun ρ=>renorm ρ (b ρ)))(A:(∫ρ,b ρ)=angle ℓ):
    reducedEnergy ℓ ≤ ∫ρ,renorm ρ (b ρ):=by
  have I:Integrable (fun ρ=>renorm ρ (rate ℓ ρ)-ℓ*rate ℓ ρ):=
    (actual_renorm_L1 H).sub ((actual_rate_L1 H).const_mul ℓ)
  have J:Integrable (fun ρ=>renorm ρ (b ρ)-ℓ*b ρ):=M.sub (B.const_mul ℓ)
  have Z:=integral_mono I J (fun ρ=>by
    change renorm ρ (rate ℓ ρ)-ℓ*rate ℓ ρ≤ renorm ρ (b ρ)-ℓ*b ρ
    have C:=actual_point_calibration ℓ ρ (b ρ) H
    rw [equality_rate ℓ ρ H]
    linarith only [C])
  rw [integral_sub (actual_renorm_L1 H) ((actual_rate_L1 H).const_mul ℓ),
      integral_sub M (B.const_mul ℓ),MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,A] at Z
  change reducedEnergy ℓ-ℓ*angle ℓ≤ (∫ρ,renorm ρ (b ρ))-ℓ*angle ℓ at Z
  linarith only [Z]

#print axioms profile_jet
#print axioms true_angle_limit
#print axioms true_energy_limit
#print axioms actual_fixed_angle_minimal
end AdS5CFT4.Localization.InternalCusp

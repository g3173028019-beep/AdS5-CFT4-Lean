import AdS5CFT4.Perturbative.O6CutoffContinuity

/-! Actual charge readout has an independently measured unbounded lower
bound. Continuity/inversion of the physical cutoff map are
separate and not claimed here. -/
noncomputable section
namespace AdS5CFT4.Perturbative.O6Dilute
open Real Set MeasureTheory Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance finiteDomainCharge:IsFiniteMeasure (volume:Measure Domain):=
  ⟨by rw [real_domain_volume];norm_num⟩

theorem actual_H_L1(f:H):Integrable (fun x:Domain=>f x):=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def chargeIntegralLin:H→ₗ[ℝ]ℝ where
  toFun f:=∫x:Domain,f x
  map_add' f g:=by exact integral_add (actual_H_L1 f) (actual_H_L1 g)
  map_smul' c f:=by exact integral_smul c _

theorem chargeIntegralBound(f:H):‖chargeIntegralLin f‖≤2*‖f‖:=by
  change ‖∫x:Domain,f x‖≤_
  have E:=norm_integral_le_of_norm_le_const (μ:=(volume:Measure Domain))
    (ae_of_all _ (fun x=>ContinuousMap.norm_coe_le_norm f x))
  rw [domain_mass] at E
  exact E.trans_eq (by ring)

def chargeIntegral:H→L[ℝ]ℝ:=chargeIntegralLin.mkContinuous 2 chargeIntegralBound

def particleDensity(m B:ℝ):ℝ:=B/(2*π)*∫x:Domain,cutoffState m B x

theorem particle_zero(m:ℝ):particleDensity m 0=0:=by unfold particleDensity;rw [zero_div,zero_mul]

theorem drive_mass_exact(m:ℝ){B:ℝ}(P:0<B):
    B*∫x:Domain,m*cosh (B*(x:ℝ))=2*m*sinh B:=by
  rw [integral_subtype measurableSet_Icc (fun x:ℝ=>m*cosh (B*x)),
    integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num:-1≤(1:ℝ)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left cosh P.ne',
    smul_eq_mul,mul_neg,mul_one]
  have E:(∫t in -B..B,cosh t)=sinh B-sinh (-B):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hasDerivAt_sinh t)
      (continuous_cosh.intervalIntegrable _ _)
  rw [E,sinh_neg]
  field_simp [P.ne'] <;>ring

theorem physical_particle_lower {m B:ℝ}(M:0 < m)(P:0<B):m*sinh B/π≤particleDensity m B:=by
  unfold particleDensity
  rw [cutoff_positive_agrees m P]
  have E:(∫x:Domain,m*cosh (B*(x:ℝ)))≤∫x:Domain,densityAll m P x:=by
    apply integral_mono (actual_H_L1 (drive m B)) (actual_H_L1 (densityAll m P))
    intro x
    exact density_lower_bound M P x
  have J:=mul_le_mul_of_nonneg_left E P.le
  rw [drive_mass_exact m P] at J
  calc m*sinh B/π=(2*m*sinh B)/(2*π):=by ring
       _≤(B*∫x:Domain,densityAll m P x)/(2*π):=(div_le_div_iff_of_pos_right (by positivity)).2 J
       _=_:=by ring

#print axioms drive_mass_exact
#print axioms physical_particle_lower
end AdS5CFT4.Perturbative.O6Dilute

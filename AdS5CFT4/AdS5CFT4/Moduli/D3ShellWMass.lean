import AdS5CFT4.Moduli.D3ShellMean
import AdS5CFT4.Moduli.VectorHiggs

/-! Actual distribution of bare off-diagonal W masses for two points
on a uniform S5 Coulomb shell. The physical mass is the previously
derived finite-colour scalar Hessian/vector mass, specialized to two
positions. The continuum Haar assumption is separate from actual
finite-N QFT eigenstates. The angular readout reuses the genuine
six-dimensional Haar direction theorem and does not identify the
non-gauge-invariant W rows with singlet bulk modes. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Mass
open MeasureTheory Set Real Metric AdS5CFT4.Moduli.Multi.Shell
open scoped ENNReal Interval

def shellPositions (v : ℝ) (u ω : FiveSphere) : Positions 2 :=
    fun i ↦ if i=0 then WithLp.ofLp (v • u.val) else WithLp.ofLp (v • ω.val)

def wMass (v : ℝ) (u ω : FiveSphere) : ℝ :=
  sqrt (massSq (displacement (shellPositions v u ω) 0 1))

theorem actual_wMass (v : ℝ) (u ω : FiveSphere) :
    wMass v u ω=‖v • ω.val-v • u.val‖ := by
  unfold wMass
  rw [←scalar_distance_sq,Real.sqrt_sq (norm_nonneg _)]
  simp [shellPositions,scalarCoordinates]

theorem actual_wMass_sq (v : ℝ) (u ω : FiveSphere) :
    wMass v u ω^2=2*v^2*(1-inner ℝ u.val ω.val) := by
  rw [actual_wMass,←smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    norm_sub_sq_real,mem_sphere_zero_iff_norm.mp ω.property,
    mem_sphere_zero_iff_norm.mp u.property,real_inner_comm ω.val u.val]
  ring

def cutoffMass (v δ : ℝ) : ℝ := 2*v*sin (δ/2)

theorem cutoff_square (v δ : ℝ) :
    cutoffMass v δ^2=2*v^2*(1-cos δ) := by
  have H:=cos_two_mul (δ/2)
  rw [show 2*(δ/2)=δ by ring] at H
  unfold cutoffMass
  linear_combination 2*v^2*H+4*v^2*(sin_sq_add_cos_sq (δ/2))

theorem threshold_iff {v δ : ℝ} (vp : 0 < v) (d0 : 0 ≤ δ) (dpi : δ≤π)
    (u ω : FiveSphere) :
    wMass v u ω≤cutoffMass v δ ↔ cos δ≤ inner ℝ u.val ω.val := by
  have Cn : 0 ≤ cutoffMass v δ := by
    unfold cutoffMass
    exact mul_nonneg (by positivity)
      (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]))
  have Mn : 0 ≤ wMass v u ω := by unfold wMass;positivity
  rw [←sq_le_sq₀ Mn Cn,actual_wMass_sq,cutoff_square]
  constructor
  · intro h
    by_contra hh
    nlinarith only [h,mul_pos (show 0<2*v^2 by positivity) (sub_pos.mpr (lt_of_not_ge hh))]
  · intro h
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by positivity)

def coneSet (δ : ℝ) (u : FiveSphere) : Set FiveSphere :=
  {ω | cos δ≤ inner ℝ u.val ω.val}

theorem coneSet_measurable (δ : ℝ) (u : FiveSphere) : MeasurableSet (coneSet δ u) :=
  measurableSet_le measurable_const (by fun_prop)

def massProb (v δ : ℝ) (u : FiveSphere) : ℝ :=
  sphereMeasure.real {ω | wMass v u ω≤cutoffMass v δ}/π^3

theorem angular_indicator (δ : ℝ) (d0 : 0 < δ) (dpi : δ<π) :
    angularMoment ((Ici (cos δ)).indicator (fun _ ↦ (1:ℝ≥0∞))) =
      ENNReal.ofReal (∫ θ in (0:ℝ)..δ,sin θ^4) := by
  unfold angularMoment
  have E : (∫⁻ θ in Ioo (0:ℝ) π,
      ENNReal.ofReal (sin θ^4)*((Ici (cos δ)).indicator (fun _ ↦ (1:ℝ≥0∞))) (cos θ)) =
      ∫⁻ θ in Ioo (0:ℝ) π,
        (Ioc (0:ℝ) δ).indicator (fun θ ↦ ENNReal.ofReal (sin θ^4)) θ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have H : cos δ ≤ cos θ ↔ θ≤δ :=
      strictAntiOn_cos.le_iff_ge ⟨d0.le,dpi.le⟩ ⟨hθ.1.le,hθ.2.le⟩
    by_cases q : θ≤δ <;>simp [mem_Ici,H,mem_Ioc,hθ.1,q]
  rw [E,lintegral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  have I : Ioc (0:ℝ) δ ∩ Ioo 0 π=Ioc 0 δ :=
    inter_eq_left.mpr fun t ht ↦ ⟨ht.1,ht.2.trans_lt dpi⟩
  rw [I,←ofReal_integral_eq_lintegral_ofReal (by
    exact ((continuous_sin.pow 4).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
    (ae_of_all _ fun _ ↦ by positivity),←intervalIntegral.integral_of_le d0.le]

theorem cone_measure (δ : ℝ) (d0 : 0 < δ) (dpi : δ<π) (u : FiveSphere) :
    sphereMeasure (coneSet δ u)=area5*ENNReal.ofReal (∫ θ in (0:ℝ)..δ,sin θ^4) := by
  let f : ℝ→ℝ≥0∞ := (Ici (cos δ)).indicator (fun _ ↦ 1)
  have fm : Measurable f := measurable_const.indicator measurableSet_Ici
  have J := actual_sphere_angular_measure u.val (mem_sphere_zero_iff_norm.mp u.property) f fm
  have E : (fun ω : FiveSphere ↦ f (inner ℝ u.val ω.val)) =
      (coneSet δ u).indicator (fun _ ↦ 1) := by
    funext ω
    by_cases h:cos δ≤ inner ℝ u.val ω.val <;>simp [coneSet,f,h]
  rw [E,lintegral_indicator_const (coneSet_measurable δ u),one_mul] at J
  change sphereMeasure (coneSet δ u)=area5*angularMoment
    ((Ici (cos δ)).indicator (fun _ ↦ (1:ℝ≥0∞))) at J
  rwa [angular_indicator δ d0 dpi] at J

theorem total_area_relation (u : FiveSphere) :
    π^3=area5.toReal*(3*π/8) := by
  have J:=actual_sphere_angular_measure u.val (mem_sphere_zero_iff_norm.mp u.property)
    (fun _ ↦ (1:ℝ≥0∞)) measurable_const
  rw [lintegral_const,one_mul,angularMoment_one] at J
  have E:=congrArg ENNReal.toReal J
  have A : (sphereMeasure univ).toReal=π^3 := fiveSphere_area
  rw [A,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at E
  exact E

theorem angular_mass_probability {v δ : ℝ} (vp : 0 < v) (d0 : 0 < δ) (dpi : δ<π)
    (u : FiveSphere) :
    massProb v δ u=(8/(3*π))*(∫ θ in (0:ℝ)..δ,sin θ^4) := by
  unfold massProb
  have E : {ω | wMass v u ω≤cutoffMass v δ}=coneSet δ u :=
    Set.ext fun ω ↦ threshold_iff vp d0.le dpi.le u ω
  rw [E,Measure.real_def,cone_measure δ d0 dpi u,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg d0.le (fun _ _ ↦ by positivity))]
  have H := total_area_relation u
  have A : area5.toReal/(π^3)=8/(3*π) := by
    field_simp [Real.pi_ne_zero]
    have G:(3*area5.toReal-8*π^2)*π=0:=by linear_combination -8*H
    have Z:3*area5.toReal-8*π^2=0:=(mul_eq_zero.mp G).resolve_right Real.pi_ne_zero
    linarith
  rw [←A]
  ring

#print axioms actual_wMass
#print axioms threshold_iff
#print axioms angular_mass_probability
end AdS5CFT4.Moduli.Multi.Shell.Mass

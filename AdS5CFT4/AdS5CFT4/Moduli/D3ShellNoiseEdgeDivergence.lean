import AdS5CFT4.Moduli.D3ShellNoiseProbability
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
/-! Exactly on the shell the actual harmonic mean remains integrable,
but the second moment diverges because of arbitrarily close angular
centers. Use extended variance, not Lean's real-valued totalized
variance at infinity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Filter Set MeasureTheory ProbabilityTheory
open scoped ENNReal Topology Interval
local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

private theorem one_lt_pi_ : (1:ℝ)<π:=by linarith [Real.pi_gt_three]

theorem edge_square_formula {θ:ℝ}(hp:0<θ)(hπ:θ<π):
    squareKernel 1 θ=(1+cos θ)^2/(16*(1-cos θ)^2):=by
  have ne:cos θ≠1:=by
    intro h
    exact hp.ne' ((cos_eq_one_iff_of_lt_of_lt (show -(2*π)<θ by linarith [pi_pos])
      (show θ<2*π by linarith [hπ,pi_pos])).mp h)
  unfold squareKernel
  rw [show 1-2*(1:ℝ)*cos θ+1^2=2*(1-cos θ) by ring]
  have hs:sin θ^2=1-cos θ^2:=by linarith [sin_sq_add_cos_sq θ]
  have E:sin θ^4=(1-cos θ)^2*(1+cos θ)^2:=by
    rw [show sin θ^4=(sin θ^2)^2 by ring,hs]
    ring
  rw [E]
  field_simp [sub_ne_zero.mpr ne.symm] <;>ring

theorem near_edge_lower {θ:ℝ}(hp:0<θ)(h1:θ<1):
    θ^(-4:ℝ)≤4*squareKernel 1 θ:=by
  have hπ:θ<π:=h1.trans one_lt_pi_
  have C:cos θ<1:=lt_of_le_of_ne (cos_le_one _) (by
    intro h
    exact hp.ne' ((cos_eq_one_iff_of_lt_of_lt (show -(2*π)<θ by linarith [pi_pos])
      (show θ<2*π by linarith [hπ,pi_pos])).mp h))
  have E:=Real.one_sub_sq_div_two_le_cos (x:=θ)
  have cp:0≤cos θ:=by nlinarith [mul_pos hp (sub_pos.mpr h1)]
  have D:0<1-cos θ:=sub_pos.mpr C
  have bound:4*(1-cos θ)^2≤θ^4:=by
    have e:1-cos θ≤θ^2/2:=by linarith
    have s:=pow_le_pow_left₀ D.le e 2
    nlinarith only [s]
  have numerator:1≤(1+cos θ)^2:=by nlinarith [sq_nonneg (cos θ)]
  rw [Real.rpow_neg hp.le,show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    edge_square_formula hp hπ,←one_div]
  calc
    _≤1/(4*(1-cos θ)^2):=div_le_div_of_nonneg_left (by norm_num) (by positivity) bound
    _≤(1+cos θ)^2/(4*(1-cos θ)^2):=div_le_div_of_nonneg_right numerator (by positivity)
    _=_:=by field_simp [D.ne'] <;>ring

theorem square_not_integrable:¬IntegrableOn (squareKernel 1) (Ioo 0 π):=by
  intro h
  have I:IntegrableOn (squareKernel 1) (Ioo 0 1):=h.mono_set (fun x hx=>⟨hx.1,hx.2.trans one_lt_pi_⟩)
  have K:IntegrableOn (fun θ=>θ^(-4:ℝ)) (Ioo (0:ℝ) 1):=by
    apply (I.const_mul (4:ℝ)).mono'
    · have M:Measurable (fun θ:ℝ=>θ^(-4:ℝ)):=by fun_prop
      exact M.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with θ ht
      rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg ht.1.le _)]
      exact near_edge_lower ht.1 ht.2
  have D: -1<(-4:ℝ):=(intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp K
  norm_num at D

theorem angular_second_top:angularMoment (fun x=>ENNReal.ofReal (axialG 1 x)^2)=⊤:=by
  unfold angularMoment
  have E(θ:ℝ):ENNReal.ofReal (sin θ^4)*ENNReal.ofReal (axialG 1 (cos θ))^2=
      ENNReal.ofReal (squareKernel 1 θ):=by
    rw [←ENNReal.ofReal_pow (axialG_nonneg _ _),←ENNReal.ofReal_mul (by positivity:0≤sin θ^4)]
    unfold squareKernel axialG
    rw [div_pow,one_pow,←pow_mul]
    norm_num
    congr 1
  simp_rw [E]
  by_contra n
  have M:Measurable (squareKernel 1):=by unfold squareKernel;fun_prop
  have P:0≤ᵐ[volume.restrict (Ioo 0 π)] squareKernel 1:=ae_of_all _ (fun θ=>by unfold squareKernel;positivity)
  have I:IntegrableOn (squareKernel 1) (Ioo 0 π):=
    ⟨M.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal P).mpr (lt_top_iff_ne_top.mpr n)⟩
  exact square_not_integrable I

theorem sphere_second_top(u:D3Transverse)(un:‖u‖=1):
    (∫⁻ω:FiveSphere,ENNReal.ofReal ((unitGreen 1 u ω)^2) ∂uniform)=⊤:=by
  have E:(∫⁻ω:FiveSphere,ENNReal.ofReal ((unitGreen 1 u ω)^2) ∂sphereMeasure)=⊤:=by
    simp_rw [unitGreen_eq (by norm_num:0≤(1:ℝ)) u un]
    rw [actual_sphere_angular_measure u un _ (((axialG_meas 1).pow_const 2).ennreal_ofReal)]
    have eq:(fun x=>ENNReal.ofReal ((axialG 1 x)^2))=(fun x=>ENNReal.ofReal (axialG 1 x)^2):=by
      funext x;rw [ENNReal.ofReal_pow (axialG_nonneg _ _)]
    rw [eq,angular_second_top,ENNReal.mul_top area5_nonzero]
  rw [uniform,lintegral_smul_measure,E,smul_eq_mul,ENNReal.mul_top (by exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))]

theorem edge_mean_finite(u:D3Transverse)(un:‖u‖=1):
    Integrable (unitGreen 1 u) uniform ∧ (∫ω,unitGreen 1 u ω ∂uniform)=1:=by
  obtain ⟨I,M⟩:=actual_unit_shell u un (by norm_num:0≤(1:ℝ)) (by norm_num: (1:ℝ)≤1)
  constructor
  · unfold uniform
    exact I.smul_measure (by simp [sphere_mass_pos.ne'])
  · rw [uniform_integral,M]
    field_simp [pi_ne_zero]

theorem edge_variance_top(u:D3Transverse)(un:‖u‖=1):
    evariance (unitGreen 1 u) uniform=⊤:=by
  apply evariance_eq_top (unit_meas u 1).aestronglyMeasurable
  intro H
  have I:=H.integrable_sq
  have n:0≤ᵐ[uniform] fun ω=>unitGreen 1 u ω^2:=ae_of_all _ (fun ω=>sq_nonneg _)
  have z:HasFiniteIntegral (fun ω=>unitGreen 1 u ω^2) uniform:=I.hasFiniteIntegral
  have bad: (∫⁻ω:FiveSphere,ENNReal.ofReal ((unitGreen 1 u ω)^2) ∂uniform)<⊤:=
    (hasFiniteIntegral_iff_ofReal n).mp z
  rw [sphere_second_top u un] at bad
  exact (lt_irrefl _ bad)

#print axioms square_not_integrable
#print axioms sphere_second_top
#print axioms edge_mean_finite
#print axioms edge_variance_top
end AdS5CFT4.Moduli.Multi.Shell.Noise

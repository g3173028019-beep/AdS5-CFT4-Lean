import AdS5CFT4.Moduli.D3ShellNoiseMoment
import Mathlib.Probability.Moments.Variance
/-! The exact finite-N fluctuation of the mean exterior harmonic Green
function of independently sampled equal-charge sphere centers.
The finite product probability measure is explicit; no stochastic
independence is assumed of an interacting gauge theory. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.Shell.Noise
open Real Set MeasureTheory Filter ProbabilityTheory Finset
open scoped ENNReal Topology BigOperators

local instance : IsFiniteMeasure sphereMeasure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure D3Transverse).toSphere))

instance uniform_prob : IsProbabilityMeasure uniform where
  measure_univ:=by
    unfold uniform
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel sphere_mass_pos.ne'
      (measure_ne_top _ _)]

def ensemble(N:ℕ):Measure (Fin N→FiveSphere):=Measure.pi (fun _=>uniform)
def sampleSum(N:ℕ)(t:ℝ)(u:D3Transverse)(ω:Fin N→FiveSphere):ℝ:=∑i,unitGreen t u (ω i)
def sampleMean(N:ℕ)(t:ℝ)(u:D3Transverse)(ω:Fin N→FiveSphere):ℝ:=(N:ℝ)⁻¹*sampleSum N t u ω

instance ensemble_prob(N:ℕ):IsProbabilityMeasure (ensemble N):=by unfold ensemble;infer_instance

theorem coordinate_preserves(N:ℕ)(i:Fin N):
    MeasurePreserving (fun ω:Fin N→FiveSphere=>ω i) (ensemble N) uniform:=
  measurePreserving_eval (fun _=>uniform) i

theorem sample_sum_mean(N:ℕ)(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    (∫ω,sampleSum N t u ω ∂ensemble N)=(N:ℝ):=by
  have H:=uniform_memLp u un tp tl
  have I:Integrable (unitGreen t u) uniform:=H.integrable (by norm_num)
  unfold sampleSum
  have J(i:Fin N):Integrable (fun ω:Fin N→FiveSphere=>unitGreen t u (ω i)) (ensemble N):=
    (H.comp_measurePreserving (coordinate_preserves N i)).integrable (by norm_num)
  rw [integral_finsetSum univ (fun i _=>J i)]
  have E(i:Fin N):(∫ω,unitGreen t u (ω i) ∂ensemble N)=1:=by
    have M:AEStronglyMeasurable (unitGreen t u) (Measure.map (fun ω:Fin N→FiveSphere=>ω i) (ensemble N)):=by
      rw [(coordinate_preserves N i).map_eq]
      exact I.aestronglyMeasurable
    have J:=integral_map (coordinate_preserves N i).measurable.aemeasurable M
    rw [(coordinate_preserves N i).map_eq] at J
    exact J.symm.trans (uniform_first u un tp tl)
  simp_rw [E]
  simp

theorem sample_mean(N:ℕ)(Np:0<N)(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    (∫ω,sampleMean N t u ω ∂ensemble N)=1:=by
  unfold sampleMean
  rw [integral_const_mul,sample_sum_mean N u un tp tl]
  exact inv_mul_cancel₀ (by exact_mod_cast Np.ne')

theorem sample_sum_variance(N:ℕ)(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    variance (sampleSum N t u) (ensemble N)=(N:ℝ)*(second t-1):=by
  unfold sampleSum ensemble
  rw [show (fun ω:Fin N→FiveSphere=>∑i,unitGreen t u (ω i))=∑i:Fin N,fun ω:Fin N→FiveSphere=>unitGreen t u (ω i)
    by funext ω;simp [Finset.sum_apply]]
  rw [variance_sum_pi (fun _=>uniform_memLp u un tp tl)]
  simp [single_variance u un tp tl] <;>ring

theorem sample_variance(N:ℕ)(Np:0<N)(u:D3Transverse)(un:‖u‖=1){t:ℝ}(tp:0≤t)(tl:t<1):
    variance (sampleMean N t u) (ensemble N)=(second t-1)/(N:ℝ):=by
  unfold sampleMean
  rw [variance_const_mul,sample_sum_variance N u un tp tl]
  field_simp [show (N:ℝ)≠0 by exact_mod_cast Np.ne']

/-- The independent sample is a literal finite collection of D3
source centers, each of charge C/N at radius a. This ratio is the
fluctuation of the *harmonic part* of the warp relative to C/R⁴. -/
def actualRatio(N:ℕ)(h C R a:ℝ)(u:D3Transverse)(ω:Fin N→FiveSphere):ℝ:=
  R^4/C*(multiWarp h (fun i=>a • (ω i:D3Transverse)) (fun _=>C/N) (R • u)-h)

theorem unit_norm_symm(u:D3Transverse)(un:‖u‖=1)(ω:FiveSphere)(t:ℝ):
    ‖u-t • ω.val‖^4=‖ω.val-t • u‖^4:=by
  have e:‖u-t • ω.val‖^2=‖ω.val-t • u‖^2:=by
    rw [norm_sub_sq_real,norm_sub_sq_real,norm_smul,norm_smul,un,norm_eq_of_mem_sphere ω]
    simp only [real_inner_smul_right,real_inner_comm,one_pow,mul_one] <;>ring
  nlinarith only [congrArg (fun x:ℝ=>x^2) e]

theorem actual_ratio_eq(N:ℕ)(Np:0<N){h C R a:ℝ}(Cn:C≠0)(Rp:0<R)(ap:0≤a)
    (u:D3Transverse)(un:‖u‖=1)(ω:Fin N→FiveSphere):
    actualRatio N h C R a u ω=sampleMean N (a/R) u ω:=by
  have Rn:R≠0:=Rp.ne'
  have Nn:(N:ℝ)≠0:=by exact_mod_cast Np.ne'
  unfold actualRatio sampleMean sampleSum multiWarp
  rw [add_sub_cancel_left,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  have E:R • u-a • (ω i:D3Transverse)=R • (u-(a/R) • (ω i:D3Transverse)):=by
    rw [smul_sub,smul_smul,show R*(a/R)=a by field_simp]
  rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos Rp,mul_pow,unit_norm_symm u un]
  unfold unitGreen
  by_cases n:‖(ω i).val-(a/R) • u‖^4=0
  · simp [n]
  · field_simp [Cn,Rn,Nn,n] <;>ring

theorem actual_ratio_variance(N:ℕ)(Np:0<N){h C R a:ℝ}(Cn:C≠0)(Rp:0<R)(ap:0≤a)(ar:a<R)
    (u:D3Transverse)(un:‖u‖=1):
    variance (actualRatio N h C R a u) (ensemble N)=(second (a/R)-1)/(N:ℝ) ∧
    (∫ω,actualRatio N h C R a u ω ∂ensemble N)=1:=by
  rw [show actualRatio N h C R a u=sampleMean N (a/R) u from funext (actual_ratio_eq N Np Cn Rp ap u un)]
  exact ⟨sample_variance N Np u un (div_nonneg ap Rp.le) ((div_lt_one Rp).mpr ar),
    sample_mean N Np u un (div_nonneg ap Rp.le) ((div_lt_one Rp).mpr ar)⟩

#print axioms sample_mean
#print axioms sample_variance
#print axioms actual_ratio_variance
end AdS5CFT4.Moduli.Multi.Shell.Noise

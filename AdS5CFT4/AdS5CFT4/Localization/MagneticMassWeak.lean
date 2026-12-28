import AdS5CFT4.Localization.MagneticMassMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! True weak limit of the original measured minuscule log-curvature
insertion at zero theta. No interchange of a small-coupling series and
an unbounded Cartan integral is used. -/
open Real Finset MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.MagneticMassMeasure

def jointEnv{N:ℕ}(a:Fin N)(x:cartan N):ℝ:=
  ((degree a:ℝ)*(260*MassKernel.moment 2+π^2)*5^degree a)*radius x^(degree a+1)

theorem joint_env_int{N:ℕ}(a:Fin N):Integrable (jointEnv a) (gaussianCartan N):=
  (radius_power_int N _).const_mul _

theorem joint_bound {N:ℕ}(a:Fin N){s:ℝ}(hs:|s|≤1)(x:cartan N):
    |weight a s x*insertion a s x|≤jointEnv a x:=by
  have M:0≤MassKernel.moment 2:=tsum_nonneg (fun j↦by have P:=MassKernel.p_pos j;positivity)
  have R:=radius_one x
  rw [abs_mul,abs_of_nonneg (weight_nonneg a s x)]
  calc
    _≤envelope a x*((degree a:ℝ)*(260*MassKernel.moment 2+π^2)*radius x):=
      mul_le_mul (weight_bound a hs x) (insertion_bound a hs x) (abs_nonneg _)
        (by unfold envelope;positivity)
    _=_:=by unfold envelope jointEnv;rw [mul_pow,pow_succ];ring

theorem measured_insert_int{N:ℕ}(a:Fin N){s:ℝ}(hs:|s|≤1):
    Integrable (fun x↦weight a s x*insertion a s x) (gaussianCartan N):=by
  apply (joint_env_int a).mono' ((weight_continuous a s).mul (insert_continuous a s)).aestronglyMeasurable
  exact Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact joint_bound a hs x)

def denominator{N:ℕ}(a:Fin N)(s:ℝ):ℝ:=∫x,weight a s x ∂gaussianCartan N
def numerator{N:ℕ}(a:Fin N)(s:ℝ):ℝ:=∫x,weight a s x*insertion a s x ∂gaussianCartan N
def measured{N:ℕ}(a:Fin N)(s:ℝ):ℝ:=numerator a s/denominator a s

theorem original_normalized {N:ℕ}(a:Fin N){s:ℝ}(hs:s≠0):
    (∫x,rawWeight a s x*insertion a s x ∂gaussianCartan N)/
      (∫x,rawWeight a s x ∂gaussianCartan N)=measured a s:=by
  simp_rw [original_factor,mul_assoc,integral_const_mul]
  unfold measured numerator denominator
  exact mul_div_mul_left _ _ (pow_ne_zero _ hs)

theorem denominator_limit{N:ℕ}(a:Fin N):Tendsto (denominator a) (𝓝 0) (𝓝 (denominator a 0)):=by
  apply tendsto_integral_filter_of_dominated_convergence (envelope a)
    (Eventually.of_forall (fun s↦(weight_continuous a s).aestronglyMeasurable)) ?_ (envelope_int a)
    (Eventually.of_forall (fun x↦(weight_s_continuous a x).continuousAt.tendsto))
  filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with s S
  exact Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg a s x)];exact weight_bound a (abs_le.mpr S) x)

theorem numerator_limit{N:ℕ}(a:Fin N):Tendsto (numerator a) (𝓝 0) (𝓝 (numerator a 0)):=by
  apply tendsto_integral_filter_of_dominated_convergence (jointEnv a)
    (Eventually.of_forall (fun s↦((weight_continuous a s).mul (insert_continuous a s)).aestronglyMeasurable)) ?_ (joint_env_int a)
    (Eventually.of_forall (fun x↦((weight_s_continuous a x).mul (insert_s_continuous a x)).continuousAt.tendsto))
  filter_upwards [Icc_mem_nhds (by norm_num:(-1:ℝ)<0) (by norm_num:(0:ℝ)<1)] with s S
  exact Eventually.of_forall (fun x↦by rw [Real.norm_eq_abs];exact joint_bound a (abs_le.mpr S) x)

theorem measured_weak{N:ℕ}(a:Fin N):Tendsto (measured a) (𝓝 0) (𝓝 (C a)):=by
  have P:denominator a 0≠0:=(denominator_pos a (by norm_num : |(0:ℝ)|≤1)).ne'
  have E:numerator a 0=C a*denominator a 0:=by
    unfold numerator denominator
    simp_rw [insertion_zero,mul_comm _ (C a),integral_const_mul]
  have H:measured a 0=C a:=by unfold measured; rw [E];field_simp
  rw [←H]
  exact (numerator_limit a).div (denominator_limit a) P

#print axioms measured_insert_int
#print axioms original_normalized
#print axioms measured_weak
end AdS5CFT4.Localization.MagneticMassMeasure

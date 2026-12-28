import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
/-! # Actual regular baryon-string profile with movable vertex
Let z/Z=u and 0≤γ<1 be the dimensionless conserved horizontal
momentum of the static string. Unlike the meson turning point,
the slope remains finite at u=1. The actual profile derivative,
first integral, radial end force and exact selected force-balance
γ=√15/4 all follow on the original Nambu--Goto graph. Overall
string tension T_F L² and coordinate scale Z are in the dictionary.
-/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.BaryonStringShape
def den(γ u:ℝ):ℝ:=1-γ^2*u^4
def kernel(γ u:ℝ):ℝ:=u^2/sqrt (den γ u)
def slope(γ u:ℝ):ℝ:=γ*kernel γ u
def profile(γ u:ℝ):ℝ:=∫t in (0:ℝ)..u,slope γ t
def radius(γ:ℝ):ℝ:=profile γ 1
theorem den_pos {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):0 < den γ u:=by
  have A:u^4≤1:=by simpa using pow_le_pow_left₀ U.1 U.2 4
  have B:γ^2 < 1:=by nlinarith [mul_pos (sub_pos.mpr G.2) (show 0<1+γ by linarith [G.1])]
  unfold den
  have E:=mul_le_mul_of_nonneg_left A (sq_nonneg γ)
  linarith
theorem kernel_cont {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):ContinuousAt (kernel γ) u:=by
  unfold kernel den
  fun_prop (disch:=exact (sqrt_pos.2 (den_pos G U)).ne')
theorem slope_cont {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):ContinuousAt (slope γ) u:=
  continuousAt_const.mul (kernel_cont G U)
theorem kernel_on {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):ContinuousOn (kernel γ) (Icc (0:ℝ) 1):=
  fun t T ↦(kernel_cont G T).continuousWithinAt
theorem slope_on {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):ContinuousOn (slope γ) (Icc (0:ℝ) 1):=
  continuousOn_const.mul (kernel_on G)
theorem profile_D {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):
    HasDerivAt (profile γ) (slope γ u) u:=by
  unfold profile
  apply intervalIntegral.integral_hasDerivAt_right (a:=0)
  · exact ContinuousOn.intervalIntegrable_of_Icc U.1 ((slope_on G).mono (Icc_subset_Icc le_rfl U.2))
  · apply StronglyMeasurable.stronglyMeasurableAtFilter
    apply Measurable.stronglyMeasurable;unfold slope kernel den;fun_prop
  · exact slope_cont G U
theorem radius_eq(γ:ℝ):radius γ=γ*∫u in (0:ℝ)..1,kernel γ u:=by
  unfold radius profile slope;rw [intervalIntegral.integral_const_mul]
theorem square_identity {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):
    1+(slope γ u)^2=1/den γ u:=by
  have Q:=den_pos G U
  unfold slope kernel
  rw [mul_pow,div_pow,sq_sqrt Q.le]
  field_simp [Q.ne'];unfold den;ring
theorem NG_identity {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1):
    sqrt (1+(slope γ u)^2)=1/sqrt (den γ u):=by
  rw [square_identity G U,sqrt_div zero_le_one,sqrt_one]
theorem conserved {γ u:ℝ}(G:γ∈Ico (0:ℝ) 1)(U:u∈Icc (0:ℝ) 1)(P:0 < u):
    slope γ u/(u^2*sqrt (1+(slope γ u)^2))=γ:=by
  rw [NG_identity G U]
  unfold slope kernel
  field_simp [P.ne',(sqrt_pos.2 (den_pos G U)).ne'] <;>ring
theorem end_force {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    1/sqrt (1+(slope γ 1)^2)=sqrt (1-γ^2):=by
  rw [NG_identity G (show (1:ℝ)∈Icc (0:ℝ) 1 by norm_num)];simp [den]
theorem balance {γ:ℝ}(G:γ∈Ico (0:ℝ) 1):
    1/sqrt (1+(slope γ 1)^2)=1/4↔γ=sqrt 15/4:=by
  rw [end_force G]
  constructor
  · intro H
    have A:=sq_sqrt (by nlinarith [G.1,G.2] : 0≤1-γ^2)
    rw [H] at A
    have B:=sq_sqrt (by norm_num : (0:ℝ)≤15)
    have C:γ^2=(sqrt 15/4)^2:=by nlinarith
    exact (sq_eq_sq₀ G.1 (by positivity)).mp C
  · intro E
    rw [E]
    rw [show 1-(sqrt 15/4)^2=(1/4)^2 by rw [div_pow,sq_sqrt (by norm_num : (0:ℝ)≤15)];norm_num]
    rw [sqrt_sq (by norm_num : 0≤(1/4:ℝ))]
#print axioms profile_D
#print axioms conserved
#print axioms balance
end AdS5CFT4.Localization.BaryonStringShape

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual separated four-dimensional massive Euclidean scalar
Green obtained from the standard flat heat kernel. μ is the mass
squared, Q=|x−y|²>0. The equivalent inverse proper time u=1/t
representation is checked with the actual real change of variables;
it is useful for the positive Källén–Lehmann double integral.
No contact-term/integer-Δ momentum-space Fourier formula is used. -/
noncomputable section
namespace AdS5CFT4.Protected.ScalarKL
open MeasureTheory Set Real
def posMeasure:Measure ℝ:=volume.restrict (Ioi 0)
def inverseHeat(Q μ u:ℝ):ℝ:=Real.exp (-μ/u-Q*u/4)
def heat(Q μ t:ℝ):ℝ:=(1/(16*π^2*t^2))*Real.exp (-μ*t-Q/(4*t))
def massive(Q μ:ℝ):ℝ:=(1/(16*π^2))*(∫u:ℝ in Ioi 0,inverseHeat Q μ u)
lemma inverseHeat_nonneg(Q μ u:ℝ):0 ≤ inverseHeat Q μ u:=(Real.exp_pos _).le
lemma inverseHeat_integrable(Q μ:ℝ)(hQ:0<Q)(hμ:0≤μ):
    Integrable (inverseHeat Q μ) posMeasure:=by
  have I:Integrable (fun u:ℝ=>Real.exp (-(Q/4)*u)) posMeasure:=by
    have E:Integrable (fun u:ℝ=>u^((1:ℝ)-1)*Real.exp (-((Q/4)*u))) posMeasure:=
      Integrable.of_integral_ne_zero (by
        change (∫u:ℝ in Ioi 0,u^((1:ℝ)-1)*Real.exp (-((Q/4)*u)))≠0
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num:0<(1:ℝ)) (by positivity)]
        positivity)
    simpa [sub_self,Real.rpow_zero,one_mul,neg_mul] using E
  refine I.mono' (by unfold inverseHeat;fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (inverseHeat_nonneg Q μ u)]
  unfold inverseHeat
  apply Real.exp_le_exp.mpr
  have H:0≤μ/u:=div_nonneg hμ hu.le
  rw [show -μ/u-Q*u/4= -(Q/4)*u-μ/u by ring]
  exact sub_le_self _ H
theorem actual_massive_heat(Q μ:ℝ):
    massive Q μ=∫t:ℝ in Ioi 0,heat Q μ t:=by
  unfold massive
  rw [←integral_const_mul]
  have E:=integral_comp_rpow_Ioi (fun u:ℝ=>(1/(16*π^2))*inverseHeat Q μ u) (p:=(-1:ℝ)) (by norm_num)
  rw [←E]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with t ht
  have ht0:0<t:=ht
  simp only [abs_neg,abs_one,one_mul,smul_eq_mul]
  norm_num
  unfold heat inverseHeat
  rw [Real.rpow_neg_one]
  have R:-μ/t⁻¹-Q*t⁻¹/4=-μ*t-Q/(4*t):=by field_simp [ht0.ne'] <;>ring
  rw [R]
  ring
lemma massive_nonneg(Q μ:ℝ):0≤massive Q μ:=by
  unfold massive
  exact mul_nonneg (by positivity) (integral_nonneg (inverseHeat_nonneg Q μ))
#print axioms inverseHeat_integrable
#print axioms actual_massive_heat
#print axioms massive_nonneg
end AdS5CFT4.Protected.ScalarKL

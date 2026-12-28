import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! Genuine hyperbolic Taylor ratios used in the high KK / short
AdS-distance double scaling. Actual real derivatives provide the
cubic sinh and quadratic cosh coefficients and a vanishing remainder. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Local
open Real Filter Set
open scoped Topology

lemma sinh_polynomial(t:ℝ):
 taylorWithinEval sinh 3 univ 0 t=t+t^3/6:=by
 rw [taylor_within_apply]
 simp only [iteratedDerivWithin_univ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
   iteratedDeriv_zero,iteratedDeriv_one,Real.deriv_sinh,sub_zero,smul_eq_mul]
 rw [show iteratedDeriv 2 sinh=sinh from iteratedDeriv_even_sinh 1,
     show iteratedDeriv 3 sinh=cosh from iteratedDeriv_odd_sinh 1]
 norm_num
 ring
lemma cosh_polynomial(t:ℝ):
 taylorWithinEval cosh 2 univ 0 t=1+t^2/2:=by
 rw [taylor_within_apply]
 simp only [iteratedDerivWithin_univ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
   iteratedDeriv_zero,iteratedDeriv_one,Real.deriv_cosh,sub_zero,smul_eq_mul]
 rw [show iteratedDeriv 2 cosh=cosh from iteratedDeriv_even_cosh 1]
 norm_num
 ring

theorem sinh_ratio:
 Tendsto (fun t:ℝ=>(sinh t-t)/t^3) (𝓝[>] 0) (𝓝 (1/6:ℝ)):=by
 have H:=Real.taylor_tendsto (f:=sinh) (n:=3) (x₀:=(0:ℝ)) (s:=univ)
   convex_univ (mem_univ _) contDiff_sinh.contDiffOn
 rw [nhdsWithin_univ] at H
 simp_rw [sinh_polynomial,sub_zero] at H
 have T:=(H.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).add_const (1/6:ℝ)
 rw [zero_add] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 field_simp [(show 0<t from ht).ne'] <;>ring

theorem cosh_ratio:
 Tendsto (fun t:ℝ=>(cosh t-1)/t^2) (𝓝[>] 0) (𝓝 (1/2:ℝ)):=by
 have H:=Real.taylor_tendsto (f:=cosh) (n:=2) (x₀:=(0:ℝ)) (s:=univ)
   convex_univ (mem_univ _) contDiff_cosh.contDiffOn
 rw [nhdsWithin_univ] at H
 simp_rw [cosh_polynomial,sub_zero] at H
 have T:=(H.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).add_const (1/2:ℝ)
 rw [zero_add] at T
 apply T.congr'
 filter_upwards [self_mem_nhdsWithin] with t ht
 field_simp [(show 0<t from ht).ne'] <;>ring

#print axioms sinh_ratio
#print axioms cosh_ratio
end AdS5CFT4.Protected.TenGreen.Local

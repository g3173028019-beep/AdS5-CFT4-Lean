import AdS5CFT4.Moduli.LLMAxisMicroscopicReadout
/-! Actual expectation of the microscopic axis of an arbitrary
finite Slater occupation, using the exact radial mean. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Probe
open Real MeasureTheory Finset
open scoped BigOperators

theorem actual_axis_mean {n:ℕ}{u:Fin (n+2)→ℕ}(hu:Function.Injective u){c:ℝ}(cp:0<c):
 (expect u (axisEmpirical (n+2) (c/sqrt ((n+2:ℕ):ℝ)))).re=
 1/2-∑i:Fin (n+2),gammaMoment (u i) (axisRadial c):=by
 rw [actual_axis_eq (by omega) cp]
 have F:=axis_admissible u cp
 rw [expect_affine hu (actual_stat_int F),actual_stat hu F]
 unfold traceProbe
 simp_rw [actual_gamma_diagonal]
 norm_num [Complex.add_re,Complex.mul_re,Complex.re_sum,sub_eq_add_neg]
#print axioms actual_axis_mean
end AdS5CFT4.Moduli.LLM.Probe

import AdS5CFT4.Perturbative.CircularSpectralTransport
/-! # Independent closed classical D3 circular-string Floquet trace -/
noncomputable section
namespace AdS5CFT4.Perturbative.CircularCurve
open Matrix Complex MagnonRep CircularString StringLax.Ordered Real
open scoped BigOperators Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false
theorem closedRot (m:ℤ):rot ((m:ℝ)*(2*π))=1:=by
  have a (n:ℤ):phase ((n:ℝ)*(2*π))=1:=by
    simpa [phase,mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
  ext i j;fin_cases i <;>fin_cases j <;>simp [rot,a,←neg_mul,←Int.cast_neg]
theorem exact_trace (ω z:ℝ) (m:ℤ) (Z:1-z^2≠0) (N:mag ω m z≠0):
    (T (field ω m z) (1:Mat) (2*π)).trace=phase (quasi ω m z)+phase (-quasi ω m z):=by
  rw [actual_transport _ _ _ Z N (by positivity),path]
  have R:rot (-((m:ℝ)*(2*π)))=1:=by simpa [←neg_mul,←Int.cast_neg] using (closedRot (-m))
  rw [R,Matrix.one_mul]
  have Q:step z*mag ω m z*(2*π)=quasi ω m z:=by unfold quasi;ring
  have E (u:ℝ):phase u+phase (-u)=(2:ℂ)*(Real.cos u:ℂ):=by
    simp only [phase,Complex.exp_mul_I,←Complex.ofReal_sin,←Complex.ofReal_cos,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg];ring
  rw [E]
  simp [exponent,Q,Matrix.trace,Fin.sum_univ_two,reduced,gen,Complex.real_smul] <;>ring
end AdS5CFT4.Perturbative.CircularCurve
#print axioms AdS5CFT4.Perturbative.CircularCurve.exact_trace

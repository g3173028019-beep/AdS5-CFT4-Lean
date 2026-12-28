import AdS5CFT4.Localization.BoundaryNeumannCumulant
/-! Noncentral χ² Laplace form for Y=2a Q under the original
normalized hemisphere measure. This is a transform identity
on its true open domain (not an assertion of independent
Gaussian eigenvalues, nor a guessed moment law). -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Set
namespace AdS5CFT4.Localization.BoundaryNeumann

def noncentral(n:ℕ)(a t:ℝ):ℝ:=2*exponentC n t/a
def normLaplace(n:ℕ)(a t v:ℝ):ℝ:=
  mgf (halfsq (n:=n)) (precMeasure n a t) (2*a*v)/mgf (halfsq (n:=n)) (precMeasure n a t) 0
theorem noncentral_transform(n:ℕ){a t v:ℝ}(A:0<a)(T:0<t)(V:v<1/2):
    normLaplace n a t v=exp (-(n:ℝ)^2/2*log (1-2*v)+noncentral n a t*v/(1-2*v)):=by
  have H:2*a*v<a:=by nlinarith [mul_pos A (sub_pos.mpr V)]
  have W:0<1-2*v:=by linarith
  have P(s:ℝ)(S:s<a):0 < mgf (halfsq (n:=n)) (precMeasure n a t) s:=by
    rw [measured_source n A S T.le]
    exact mul_pos (by exact_mod_cast Nat.factorial_pos n) (partition_pos n (sub_pos.mpr S) T)
  have F:0 < normLaplace n a t v:=div_pos (P _ H) (P 0 A)
  rw [←exp_log F]
  congr 1
  change Real.log (mgf (halfsq (n:=n)) (precMeasure n a t) (2*a*v)/mgf (halfsq (n:=n)) (precMeasure n a t) 0)=_
  rw [log_div (P _ H).ne' (P _ A).ne']
  change cgf (halfsq (n:=n)) (precMeasure n a t) (2*a*v)-cgf (halfsq (n:=n)) (precMeasure n a t) 0=_
  rw [measured_log n A H T,measured_log n A A T]
  unfold logLaplace noncentral
  rw [show a-2*a*v=a*(1-2*v) by ring,log_mul A.ne' W.ne',sub_zero]
  field_simp [A.ne',W.ne']
  ring
#print axioms noncentral_transform
end AdS5CFT4.Localization.BoundaryNeumann

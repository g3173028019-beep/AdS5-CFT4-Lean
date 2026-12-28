import AdS5CFT4.Localization.BoundaryNeumannQuadraticSource
/-! Exact mean and variance of the actual hemisphere Cartan quadratic
localized source. Log of the whole real Laplace integral has
noncentral-chi-square form, obtained from the real source-shifted
partition. All differentiation is on the interior where the actual
moment integrals exist. -/
noncomputable section
open Real Filter MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryNeumann

def colorCas(n:ℕ):ℝ:=(n:ℝ)*((n:ℝ)^2-1)
def exponentC(n:ℕ)(t:ℝ):ℝ:=t^2*colorCas n/24
def logConst(n:ℕ)(t:ℝ):ℝ:=(n:ℝ)*log sqrtTwoPi+((n.choose 2:ℕ):ℝ)*log t+log (normProduct n)
theorem partition_pos(n:ℕ){a t:ℝ}(A:0<a)(T:0<t):0<precPartition n a t:=by
  unfold precPartition
  rw [original_partition n (precWidth_pos A)]
  positivity [precWidth_pos A,sqtpPos,normProduct_pos n]
theorem log_precWidth{a:ℝ}(A:0<a):log (precWidth a)= -log a/2:=by
  unfold precWidth
  rw [log_sqrt (inv_nonneg.mpr A.le),log_inv]
theorem log_prec(n:ℕ){a t:ℝ}(A:0<a)(T:0<t):
    log (precPartition n a t)=-(n:ℝ)^2/2*log a+exponentC n t/a+logConst n t:=by
  have S:=precWidth_pos A
  unfold precPartition
  rw [original_partition n S,log_mul (by positivity [sqtpPos]) (normProduct_pos n).ne',
    log_mul (by positivity [sqtpPos]) (pow_ne_zero _ (mul_pos T S).ne'),
    log_mul (by positivity [sqtpPos]) (exp_ne_zero _),
    log_mul (by positivity) (pow_ne_zero _ sqtpPos.ne'),
    log_mul (pow_ne_zero _ S.ne') (pow_ne_zero _ S.ne')]
  simp_rw [log_pow,log_exp,log_mul T.ne' S.ne',log_precWidth A,degree]
  unfold exponentC colorCas logConst
  rw [degree,mul_pow,precWidth_sq A]
  ring

def logLaplace(n:ℕ)(a t s:ℝ):ℝ:= -(n:ℝ)^2/2*log (a-s)+exponentC n t/(a-s)+logConst n t+log (n.factorial:ℝ)
theorem measured_log(n:ℕ){a s:ℝ}(A:0<a)(S:s<a){t:ℝ}(T:0<t):
    cgf (halfsq (n:=n)) (precMeasure n a t) s=logLaplace n a t s:=by
  unfold cgf logLaplace
  rw [measured_source n A S T.le,log_mul (by exact_mod_cast Nat.factorial_ne_zero n) (partition_pos n (sub_pos.mpr S) T).ne',
    log_prec n (sub_pos.mpr S) T]
  ring
def meanSlope(n:ℕ)(a t s:ℝ):ℝ:=(n:ℝ)^2/(2*(a-s))+exponentC n t/(a-s)^2
def varianceSlope(n:ℕ)(a t s:ℝ):ℝ:=(n:ℝ)^2/(2*(a-s)^2)+2*exponentC n t/(a-s)^3
theorem logSlope(n:ℕ){a s:ℝ}(H:s<a)(t:ℝ):HasDerivAt (logLaplace n a t) (meanSlope n a t s) s:=by
  have P:0<a-s:=sub_pos.mpr H
  have D:HasDerivAt (fun s:ℝ↦a-s) (-1) s:=by simpa using (hasDerivAt_const s a).fun_sub (hasDerivAt_id' s)
  convert ((((D.log P.ne').const_mul (-(n:ℝ)^2/2)).add ((hasDerivAt_const s (exponentC n t)).div D P.ne')).add_const (logConst n t)).add_const (log (n.factorial:ℝ)) using 1
  · rfl
  · unfold meanSlope
    field_simp [P.ne'];ring
theorem slopeD(n:ℕ){a s:ℝ}(H:s<a)(t:ℝ):HasDerivAt (meanSlope n a t) (varianceSlope n a t s) s:=by
  have P:0<a-s:=sub_pos.mpr H
  have D:HasDerivAt (fun s:ℝ↦a-s) (-1) s:=by simpa using (hasDerivAt_const s a).fun_sub (hasDerivAt_id' s)
  convert ((hasDerivAt_const s ((n:ℝ)^2)).div (D.const_mul 2) (mul_ne_zero (by norm_num) P.ne')).add ((hasDerivAt_const s (exponentC n t)).div (D.pow 2) (pow_ne_zero _ P.ne')) using 1
  · rfl
  · unfold varianceSlope
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply,zero_mul,zero_sub]
    field_simp [P.ne']

theorem cgf_D(n:ℕ){a s:ℝ}(A:0<a)(S:s<a){t:ℝ}(T:0<t):
    HasDerivAt (cgf (halfsq (n:=n)) (precMeasure n a t)) (meanSlope n a t s) s:=by
  apply (logSlope n S t).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds S] with y Y
  exact measured_log n A Y T
theorem cgf_DD(n:ℕ){a s:ℝ}(A:0<a)(S:s<a){t:ℝ}(T:0<t):
    iteratedDeriv 2 (cgf (halfsq (n:=n)) (precMeasure n a t)) s=varianceSlope n a t s:=by
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one]
  have E:deriv (cgf (halfsq (n:=n)) (precMeasure n a t))=ᶠ[𝓝 s] meanSlope n a t:=by
    filter_upwards [Iio_mem_nhds S] with y Y
    exact (cgf_D n A Y T).deriv
  rw [E.deriv_eq,(slopeD n S t).deriv]

def actualMean(n:ℕ)(a t:ℝ):ℝ:=(∫x,halfsq x ∂precMeasure n a t)/(precMeasure n a t).real univ
def actualSecond(n:ℕ)(a t:ℝ):ℝ:=(∫x,(halfsq x)^2 ∂precMeasure n a t)/(precMeasure n a t).real univ
def actualVariance(n:ℕ)(a t:ℝ):ℝ:=actualSecond n a t-(actualMean n a t)^2
theorem mean_exact(n:ℕ){a t:ℝ}(A:0<a)(T:0<t):actualMean n a t=(n:ℝ)^2/(2*a)+exponentC n t/a^2:=by
  unfold actualMean
  rw [←deriv_cgf_zero (open_exp_domain n A T.le (show (0:ℝ)∈Iio a from A)),(cgf_D n A A T).deriv]
  simp [meanSlope]
theorem variance_exact(n:ℕ){a t:ℝ}(A:0<a)(T:0<t):
    actualVariance n a t=(n:ℝ)^2/(2*a^2)+2*exponentC n t/a^3:=by
  have H:=iteratedDeriv_two_cgf (open_exp_domain n A T.le (show (0:ℝ)∈Iio a from A))
  rw [cgf_DD n A A T] at H
  simp only [zero_mul,exp_zero,mul_one,mgf_zero',deriv_cgf_zero (open_exp_domain n A T.le (show (0:ℝ)∈Iio a from A))] at H
  change varianceSlope n a t 0=actualVariance n a t at H
  simpa [varianceSlope] using H.symm

#print axioms measured_log
#print axioms mean_exact
#print axioms variance_exact
end AdS5CFT4.Localization.BoundaryNeumann

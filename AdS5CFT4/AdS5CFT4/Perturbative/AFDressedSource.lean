import AdS5CFT4.Perturbative.BESCuspFredholm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Actual SU(2) antiferromagnetic thermodynamic density, source
Rej--Staudacher--Zieme hep-th/0702151 Eq.(5.2).
The Fermi factor differs from the high-spin BES Bose source.
Use a genuine continuous desingularization zbar(t) of t/(e^t−1),
so the same checked thermal operator construction can be reused
without assuming boundedness of the original weighted unknown. -/
noncomputable section
namespace AdS5CFT4.Perturbative.AF
open Real MeasureTheory Set Filter BES BES.Cusp
open scoped Interval Topology BoundedContinuousFunction

def fermi(t:ℝ):ℝ:=1/(exp t+1)
def expMean(t:ℝ):ℝ:=∫r in (0:ℝ)..1,exp (t*r)
def zbar(t:ℝ):ℝ:=(expMean t)⁻¹
def ratioF(t:ℝ):ℝ:=expMean t/(exp t+1)
def reflectF(t:ℝ):ℝ:=(exp t-1)/(exp t+1)

theorem mean_pos(t:ℝ):0<expMean t:=by
  unfold expMean
  exact intervalIntegral.integral_pos (a:=0) (b:=1) (f:=fun r:ℝ=>exp (t*r)) (by norm_num)
    (by fun_prop) (fun r _=>(exp_pos _).le) ⟨0,by norm_num,exp_pos _⟩

theorem mean_evaluation(t:ℝ):t*expMean t=exp t-1:=by
  have D(r:ℝ):HasDerivAt (fun r=>exp (t*r)) (t*exp (t*r)) r:=by
    convert ((hasDerivAt_id' r).const_mul t).exp using 1
    ring
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1)
    (fun r _=>D r) ((show Continuous (fun r=>t*exp (t*r)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at E
  simpa [expMean] using E

theorem mean_cont:Continuous expMean:=by
  unfold expMean
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (show Continuous (fun r:ℝ×ℝ=>exp (r.1*r.2)) by fun_prop) _ _

theorem ratio_cont:Continuous ratioF:=mean_cont.div (by fun_prop) (fun t=>by positivity)

theorem ratio_pos(t:ℝ):0<ratioF t:=div_pos (mean_pos t) (by positivity)

theorem ratio_bound(t:ℝ):|ratioF t|≤1:=by
  rw [abs_of_pos (ratio_pos t)]
  unfold ratioF
  apply (div_le_iff₀ (by positivity:0<exp t+1)).mpr
  rw [one_mul]
  unfold expMean
  have B(r:ℝ)(R:r∈Icc (0:ℝ) 1):exp (t*r)≤exp t+1:=by
    by_cases T:0≤t
    · exact (exp_le_exp.mpr (by nlinarith [mul_nonneg T (sub_nonneg.mpr R.2)])).trans (by linarith)
    · have H:t*r≤0:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge T) R.1
      have J:=exp_le_exp.mpr H
      rw [exp_zero] at J
      exact J.trans (by linarith [exp_pos t])
  have E:=intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) (by norm_num)
    ((show Continuous (fun r=>exp (t*r)) by fun_prop).intervalIntegrable _ _) intervalIntegrable_const B
  simpa using E

theorem ratio_reflect(t:ℝ):t*ratioF t=reflectF t:=by
  unfold ratioF reflectF
  rw [←mul_div_assoc,mean_evaluation]

theorem reflect_bound(t:ℝ):|reflectF t|≤1:=by
  unfold reflectF
  rw [abs_div,abs_of_pos (by positivity:0<exp t+1)]
  apply (div_le_iff₀ (by positivity:0<exp t+1)).mpr
  apply abs_le.mpr
  constructor <;> linarith [exp_pos t]

theorem reflect_cont:Continuous reflectF:=by
  unfold reflectF;fun_prop (disch:=intro t;positivity)

theorem zbar_actual{t:ℝ}(T:0<t):zbar t=z t:=by
  unfold zbar z boseMoment
  have H:exp t-1≠0:=sub_ne_zero.mpr (ne_of_gt (one_lt_exp_iff.mpr T))
  have E:expMean t=(exp t-1)/t:=(eq_div_iff T.ne').mpr (by linarith [mean_evaluation t,mul_comm t (expMean t)])
  rw [E,inv_div,pow_one]

theorem zbar_zero:zbar 0=1:=by simp [zbar,expMean]
theorem ratio_zero:ratioF 0=1/2:=by simp [ratioF,expMean];norm_num

theorem actual_fermi_factor(t:ℝ):zbar t*ratioF t=fermi t:=by
  unfold zbar ratioF fermi
  field_simp [(mean_pos t).ne',show exp t+1≠0 by positivity]
  <;> ring

def afKernel(g:ℝ):Kernel where
  run:=fun t s=>reflectF t*Kd g t s
  cap:=2*g^2*moment 1
  nonneg:=by positivity [(moment_pos 1 (by decide)).le]
  continuous:=(reflect_cont.comp continuous_fst).mul (continuous_Kd g)
  bound:=fun t s=>by
    rw [abs_mul]
    exact (mul_le_mul (reflect_bound t) (Kd_bound g t s) (abs_nonneg _) (by positivity [(moment_pos 1 (by decide)).le])).trans_eq (one_mul _)

def afSource(g:ℝ):B:=bounded (fun t=>ratioF t*bessel0 (g*t)) 1
  (ratio_cont.mul (continuous_bessel0.comp (by fun_prop)))
  (fun t=>by rw [abs_mul]; exact (mul_le_mul (ratio_bound t) (bessel0_bound (g*t)) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num))

theorem afSource_eval(g t:ℝ):afSource g t=ratioF t*bessel0 (g*t):=rfl

theorem afSource_norm(g:ℝ):‖afSource g‖≤1:=bounded_norm _ _ (by norm_num) _ _

theorem af_contraction(g:ℝ):contraction g (afKernel g)=8*g^4*(moment 1)^2:=by
  unfold contraction afKernel
  ring

#print axioms actual_fermi_factor
#print axioms afSource_norm
#print axioms af_contraction
end AdS5CFT4.Perturbative.AF

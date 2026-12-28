import AdS5CFT4.SUSY.PositiveMellinPowers
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The growing logarithmic interval of the genuine first Mellin inverse
With R=−log U the two logistic factors delimit an interval of length R.
After rescaling t=Rx the density tends to the unit interval indicator.
Every positive numerator shift suppresses the whole interval, not just
a discrete sample. The global real envelope is independent of Im z. -/
open Real Set MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Lightcone
open Schwinger

def shape (R t:ℝ):=sigmoid t*sigmoid (R-t)
def damp (n:ℕ)(z:ℂ)(R t:ℝ):=powc (shape R t) z*(sigmoid (-t):ℂ)^n
def env (d x:ℝ):= (Iic (0:ℝ)).indicator (fun t↦exp (d*t)) x+
  (Ioc (0:ℝ) 1).indicator (fun _↦(1:ℝ)) x+
  (Ioi (1:ℝ)).indicator (fun t↦exp (d*(1-t))) x

theorem spos (R t:ℝ):0<shape R t:=mul_pos (sigmoid_pos _) (sigmoid_pos _)
theorem sleft (R t:ℝ):shape R t≤sigmoid t:=
  mul_le_of_le_one_right (sigmoid_nonneg _) (sigmoid_le_one _)
theorem sright (R t:ℝ):shape R t≤sigmoid (R-t):=
  mul_le_of_le_one_left (sigmoid_nonneg _) (sigmoid_le_one _)
theorem sexp (t:ℝ):sigmoid t≤exp t:=by
  have H:=sigmoid_mul_rexp_neg (-t)
  simp only [neg_neg] at H
  rw [←H];exact mul_le_of_le_one_left (exp_pos _).le (sigmoid_le_one _)

theorem dcont (n:ℕ)(z:ℂ)(R:ℝ):Continuous (damp n z R):=by
  have sc:Continuous (shape R):=continuous_sigmoid.mul (continuous_sigmoid.comp (continuous_const.sub continuous_id))
  unfold damp powc
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (sc.log (fun t↦(spos R t).ne'))).mul_const _)).mul
    ((Complex.continuous_ofReal.comp (continuous_sigmoid.comp continuous_neg)).pow n)

theorem dnorm (n:ℕ)(z:ℂ)(R t:ℝ):‖damp n z R t‖≤(shape R t)^z.re:=by
  unfold damp;rw [norm_mul,norm_pow,pc_norm _ _ (spos _ _),Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sigmoid_pos _)]
  exact mul_le_of_le_one_right (rpow_nonneg (spos _ _).le _) (pow_le_one₀ (sigmoid_nonneg _) (sigmoid_le_one _))

theorem env_int {d:ℝ}(h:0<d):Integrable (env d):=by
  have L:Integrable ((Iic (0:ℝ)).indicator (fun t↦exp (d*t))):=(integrableOn_exp_mul_Iic h 0).integrable_indicator measurableSet_Iic
  have M:Integrable ((Ioc (0:ℝ) 1).indicator (fun _↦(1:ℝ))):=(integrableOn_const (s:=Ioc (0:ℝ) 1) (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have T: IntegrableOn (fun t:ℝ↦exp (d*(1-t))) (Ioi 1):=by
    have H:IntegrableOn (fun t:ℝ↦exp d*exp ((-d)*t)) (Ioi 1):=(integrableOn_exp_mul_Ioi (neg_neg_of_pos h) 1).const_mul _
    simpa only [←exp_add,show ∀t:ℝ,d+-d*t=d*(1-t) by intro t;ring] using H
  exact (L.add M).add (T.integrable_indicator measurableSet_Ioi)

theorem envelope (n:ℕ){z:ℂ}(d:0<z.re){R:ℝ}(h:1≤R)(x:ℝ):‖damp n z R (R*x)‖≤env z.re x:=by
  apply (dnorm ..).trans
  have cmp {c:ℝ}(le:shape R (R*x)≤exp c):(shape R (R*x))^z.re≤exp (z.re*c):=by
    rw [mul_comm z.re c,exp_mul];exact rpow_le_rpow (spos _ _).le le d.le
  by_cases l:x≤0
  · simp only [env,Set.indicator_of_mem (show x∈Iic (0:ℝ) from l),Set.indicator_of_notMem (show x∉Ioc (0:ℝ) 1 by exact fun q↦l.not_gt q.1),
      Set.indicator_of_notMem (show x∉Ioi (1:ℝ) by intro q;change 1<x at q;linarith),add_zero]
    exact cmp (c:=x) ((sleft ..).trans ((sexp _).trans (exp_le_exp.mpr (by nlinarith only [l,h,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) l]))))
  · by_cases r:x≤1
    · simp only [env,Set.indicator_of_notMem (show x∉Iic (0:ℝ) from l),Set.indicator_of_mem (show x∈Ioc (0:ℝ) 1 from ⟨lt_of_not_ge l,r⟩),
        Set.indicator_of_notMem (show x∉Ioi (1:ℝ) from r.not_gt),zero_add,add_zero]
      exact rpow_le_one (spos _ _).le ((sleft ..).trans (sigmoid_le_one _)) d.le
    · simp only [env,Set.indicator_of_notMem (show x∉Iic (0:ℝ) from l),Set.indicator_of_notMem (show x∉Ioc (0:ℝ) 1 from fun q↦r q.2),
        Set.indicator_of_mem (show x∈Ioi (1:ℝ) from lt_of_not_ge r),zero_add]
      exact cmp (c:=1-x) ((sright ..).trans ((sexp _).trans (exp_le_exp.mpr (by nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (le_of_not_ge r))]))))

def limit (n:ℕ)(x:ℝ):ℂ:= (Ioo (0:ℝ) 1).indicator (fun _↦if n=0 then (1:ℂ) else 0) x

theorem point (n:ℕ){z:ℂ}(d:0<z.re){x:ℝ}(l:x≠0)(r:x≠1):
    Tendsto (fun R↦damp n z R (R*x)) atTop (𝓝 (limit n x)):=by
  have pos {c:ℝ}(h:0<c):Tendsto (fun R:ℝ↦sigmoid (R*c)) atTop (𝓝 1):=
    tendsto_sigmoid_atTop.comp ((tendsto_mul_const_atTop_of_pos h).mpr tendsto_id)
  have neg {c:ℝ}(h:c<0):Tendsto (fun R:ℝ↦sigmoid (R*c)) atTop (𝓝 0):=
    tendsto_sigmoid_atBot.comp ((tendsto_mul_const_atBot_of_neg h).mpr tendsto_id)
  have zero_if (u:Tendsto (fun R:ℝ↦shape R (R*x)) atTop (𝓝 (0:ℝ))):
      Tendsto (fun R↦damp n z R (R*x)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun R↦norm_nonneg _) (fun R↦dnorm ..) (u.rpow_const_nhds_zero d)
  by_cases hx:x<0
  · rw [limit,Set.indicator_of_notMem (show x∉Ioo (0:ℝ) 1 from fun q↦hx.asymm q.1)]
    exact zero_if (squeeze_zero (fun R↦(spos ..).le) (fun R↦sleft ..) (neg hx))
  · by_cases hy:1<x
    · rw [limit,Set.indicator_of_notMem (show x∉Ioo (0:ℝ) 1 from fun q↦hy.asymm q.2)]
      apply zero_if;apply squeeze_zero (fun R↦(spos ..).le) (fun R↦sright ..)
      simpa only [mul_sub,mul_one] using neg (c:=1-x) (by linarith)
    · have X:0<x:=lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm l)
      have Y:x<1:=lt_of_le_of_ne (le_of_not_gt hy) r
      have S:Tendsto (fun R:ℝ↦shape R (R*x)) atTop (𝓝 1):=by
        simpa only [shape,mul_sub,mul_one,one_mul] using (pos X).mul (pos (c:=1-x) (by linarith))
      have P:Tendsto (fun R:ℝ↦powc (shape R (R*x)) z) atTop (𝓝 1):=by
        unfold powc;simpa [Function.comp_def] using Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp (S.log one_ne_zero)).mul_const z)
      have K:Tendsto (fun R:ℝ↦(sigmoid (-(R*x)):ℂ)) atTop (𝓝 0):=by
        simpa only [Function.comp_def,mul_neg,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp (neg (c:=-x) (by linarith))
      rw [limit,Set.indicator_of_mem (show x∈Ioo (0:ℝ) 1 from ⟨X,Y⟩)]
      by_cases N:n=0
      · simpa [damp,N] using P
      · simpa [damp,N,zero_pow N] using P.mul (K.pow n)

def average (n:ℕ)(z:ℂ)(R:ℝ):=∫x,damp n z R (R*x)

theorem average_bound (n:ℕ){z:ℂ}(d:0<z.re){R:ℝ}(h:1≤R):‖average n z R‖≤∫x,env z.re x:=
  (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ (fun _↦norm_nonneg _))
    (env_int d) (ae_of_all _ (envelope n d h)))

theorem average_limit (n:ℕ){z:ℂ}(d:0<z.re):Tendsto (average n z) atTop (𝓝 (if n=0 then (1:ℂ) else 0)):=by
  have X:=tendsto_integral_filter_of_dominated_convergence (μ:=(volume:Measure ℝ)) (F:=fun R x↦damp n z R (R*x))
    (f:=limit n) (env z.re)
    (Eventually.of_forall (fun R↦((dcont n z R).comp (continuous_const.mul continuous_id)).aestronglyMeasurable))
    ((eventually_ge_atTop (1:ℝ)).mono (fun R h↦ae_of_all _ (envelope n d h))) (env_int d)
    (by filter_upwards [volume.ae_ne (0:ℝ),volume.ae_ne (1:ℝ)] with x l r;exact point n d l r)
  unfold average;simpa [limit,integral_indicator measurableSet_Ioo,integral_const] using X

#print axioms average_limit
end AdS5CFT4.SUSY.Lightcone

import AdS5CFT4.Gauge.CartanChiralFermi
import Mathlib.Analysis.Calculus.ParametricIntegral
/-! Genuine thermal particle-plus-antiparticle first-energy
moment: begin with the logarithmic primitive already used for
the chiral charge integral. Differentiation in chemical potential
uses a true exponentially integrable uniform bound, giving the
quadratic relative coefficient without any ζ-value or anomaly
assumption. The integration-by-parts relation to p nF follows
in a separate short leaf. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real Set Filter MeasureTheory Metric
open scoped Topology
open AdS5CFT4.Gauge.CartanChiral
def expTail (T ν p:ℝ):ℝ:=exp ((ν-p)/T)
theorem tail_limit {T:ℝ}(tp:0<T)(ν:ℝ):Tendsto (expTail T ν) atTop (𝓝 0):=by
  have A:Tendsto (fun s:ℝ=>ν-s) atTop atBot:=by
    apply tendsto_atBot.mpr;intro b
    filter_upwards [eventually_ge_atTop (ν-b)] with s hs
    linarith
  exact Real.tendsto_exp_atBot.comp (A.atBot_div_const tp)
theorem tail_integrable {T:ℝ}(tp:0<T)(ν:ℝ):IntegrableOn (expTail T ν) (Ioi 0):=by
  have A(p:ℝ):HasDerivAt (fun s=> -T*expTail T ν s) (expTail T ν p) p:=by
    unfold expTail
    apply ((((hasDerivAt_id' p).const_sub ν).div_const T).exp.const_mul (-T)).congr_deriv
    field_simp [tp.ne'] <;>ring
  exact integrableOn_Ioi_deriv_of_nonneg' (fun p _=>A p) (fun p _=>(exp_pos _).le)
    (by simpa using (tail_limit tp ν).const_mul (-T))
theorem fermi_tail (T ν p:ℝ):fermiOcc T ν p≤expTail T ν p:=by
  unfold fermiOcc expTail
  rw [show (ν-p)/T= -((p-ν)/T) by ring,exp_neg,←one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith)
def logOcc (T ν p:ℝ):ℝ:=T*log (1+expTail T ν p)
theorem log_nonneg {T:ℝ}(tp:0<T)(ν p:ℝ):0≤logOcc T ν p:=by
  unfold logOcc;apply mul_nonneg tp.le;exact Real.log_nonneg (by unfold expTail;linarith [exp_pos ((ν-p)/T)])
theorem log_upper {T:ℝ}(tp:0<T)(ν p:ℝ):logOcc T ν p≤T*expTail T ν p:=by
  unfold logOcc
  exact mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (show 0<1+expTail T ν p by unfold expTail;positivity)]) tp.le
theorem log_cont (T ν:ℝ):Continuous (logOcc T ν):=by
  unfold logOcc expTail
  have C:Continuous (fun p:ℝ=>1+exp ((ν-p)/T)):=by fun_prop
  exact (C.log (fun p=>by positivity)).const_mul T
theorem log_integrable {T:ℝ}(tp:0<T)(ν:ℝ):IntegrableOn (logOcc T ν) (Ioi 0):=by
  apply (tail_integrable tp ν |>.const_mul T).mono' (log_cont T ν).aestronglyMeasurable
  filter_upwards with p
  rw [Real.norm_of_nonneg (log_nonneg tp ν p)]
  exact log_upper tp ν p
theorem log_mu_jet {T:ℝ}(tp:0<T)(ν p:ℝ):HasDerivAt (fun u=>logOcc T u p) (fermiOcc T ν p) ν:=by
  unfold logOcc expTail
  have A:=((hasDerivAt_id' ν).sub_const p).div_const T
  apply (((A.exp.const_add 1).log (by positivity :1+exp ((ν-p)/T)≠0)).const_mul T).congr_deriv
  unfold fermiOcc
  rw [show (p-ν)/T= -((ν-p)/T) by ring,exp_neg]
  field_simp [tp.ne',exp_ne_zero,(show 0<1+exp ((ν-p)/T) by positivity).ne'] <;>ring
def pairLog (T ν p:ℝ):ℝ:=logOcc T ν p+logOcc T (-ν) p
def pairPrimitiveMoment (T ν:ℝ):ℝ:=∫p:ℝ in Ioi 0,pairLog T ν p
theorem pair_log_jet {T:ℝ}(tp:0<T)(ν p:ℝ):
    HasDerivAt (fun u=>pairLog T u p) (fermiOcc T ν p-fermiOcc T (-ν) p) ν:=by
  unfold pairLog
  apply ((log_mu_jet tp ν p).fun_add ((log_mu_jet tp (-ν) p).comp ν (hasDerivAt_neg ν))).congr_deriv
  ring
theorem pair_log_derivative {T:ℝ}(tp:0<T)(ν:ℝ):
    HasDerivAt (pairPrimitiveMoment T) ν ν:=by
  let s:=Ioo (ν-1) (ν+1)
  have hs:s∈𝓝 ν:=Ioo_mem_nhds (by linarith) (by linarith)
  have meas(x:ℝ):AEStronglyMeasurable (pairLog T x) (volume.restrict (Ioi (0:ℝ))):=
    ((log_cont T x).add (log_cont T (-x))).aestronglyMeasurable
  have I:IntegrableOn (pairLog T ν) (Ioi 0):=(log_integrable tp ν).add (log_integrable tp (-ν))
  have C (x:ℝ):Continuous (fermiOcc T x):=by
    unfold fermiOcc
    have A:Continuous (fun p:ℝ=>1+exp ((p-x)/T)):=by fun_prop
    exact continuous_const.div A (fun p=>show 1+exp ((p-x)/T)≠0 by positivity)
  have B(p:ℝ)(x:ℝ)(hx:x∈s):
      ‖fermiOcc T x p-fermiOcc T (-x) p‖≤2*expTail T (|ν|+1) p:=by
    have E:x≤|ν|+1:=by unfold s at hx;linarith [hx.2,le_abs_self ν]
    have F:-x≤|ν|+1:=by unfold s at hx;linarith [hx.1,neg_le_abs ν]
    have A(c:ℝ)(hc:c≤|ν|+1):expTail T c p≤expTail T (|ν|+1) p:=
      exp_le_exp.mpr (div_le_div_of_nonneg_right (sub_le_sub_right hc p) tp.le)
    calc _≤‖fermiOcc T x p‖+‖fermiOcc T (-x) p‖:=norm_sub_le _ _
         _=fermiOcc T x p+fermiOcc T (-x) p:=by rw [Real.norm_of_nonneg (fermi_pos ..).le,Real.norm_of_nonneg (fermi_pos ..).le]
         _≤_:=by linarith [(fermi_tail T x p).trans (A x E),(fermi_tail T (-x) p).trans (A (-x) F)]
  have J:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=pairLog T) (F':=fun ν p=>fermiOcc T ν p-fermiOcc T (-ν) p)
    (bound:=fun p=>2*expTail T (|ν|+1) p) hs
    (Eventually.of_forall meas) I ((C ν).sub (C (-ν))).aestronglyMeasurable
    (Eventually.of_forall B) ((tail_integrable tp (|ν|+1)).const_mul 2)
    (Eventually.of_forall (fun p x hx=>pair_log_jet tp x p))
  rw [actual_thermal_charge_integral tp ν] at J
  exact J.2
theorem quadratic_primitive_moment {T:ℝ}(tp:0<T)(ν:ℝ):
    pairPrimitiveMoment T ν=pairPrimitiveMoment T 0+ν^2/2:=by
  let f:=fun x=>pairPrimitiveMoment T x-x^2/2
  have D(x:ℝ):HasDerivAt f 0 x:=by
    unfold f
    apply ((pair_log_derivative tp x).fun_sub ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv
    ring
  have E:=is_const_of_deriv_eq_zero (fun x=>(D x).differentiableAt) (fun x=>(D x).deriv) ν 0
  unfold f at E
  linarith
#print axioms pair_log_derivative
#print axioms quadratic_primitive_moment
end AdS5CFT4.Gauge.CartanVortical

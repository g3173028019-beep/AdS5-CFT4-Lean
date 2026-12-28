import AdS5CFT4.Protected.AllExtremalPlanar
import AdS5CFT4.Protected.ExtremalThreeSchemes

/-! # Independently normalized extremal single-trace dictionary
Use each finite-rank operator's own measured complex-Gaussian two-point
function. At fixed positive integer windings q,r≥2 the observed coefficient
times N tends to √(qr(q+r)), including equal external traces. The regulated
tree-level bulk calculation uses its independently specified source and KK
coupling. Neither normalization is chosen from the other. -/
noncomputable section
namespace AdS5CFT4.Protected.ExtremeTrace
open Real MeasureTheory Filter MvPolynomial Finset TraceSplit
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (readMatrix Mat)
open scoped Topology
def sigma (N k:ℕ):ℝ:=(Gaussian.inner (tr N k) (tr N k)).re
def gram3(N q r:ℕ):ℝ:=sigma N q*sigma N r*sigma N (q+r)
def measuredUnit(N q r:ℕ):ℝ:=(three N q r).re/sqrt (gram3 N q r)
lemma id_probe (N k:ℕ):eval (readMatrix (1:Mat N)) (tr N k)=(N:ℂ):=by rw [eval_tr];simp
lemma nonzero_trace {N:ℕ} (h:0<N) (k:ℕ):tr N k≠0:=by
 intro z;have q:=congrArg (eval (readMatrix (1:Mat N))) z
 rw [id_probe,map_zero] at q;exact h.ne' (by exact_mod_cast q)
lemma positive_sigma {N:ℕ} (hn:0<N) (k:ℕ):0<sigma N k:=Gaussian.self_pos _ (nonzero_trace hn k)
lemma positive_gram {N:ℕ} (hn:0<N) (q r:ℕ):0<gram3 N q r:=
 mul_pos (mul_pos (positive_sigma hn _) (positive_sigma hn _)) (positive_sigma hn _)
lemma color_integer(N q r:ℕ) (hq:0<q) (hr:0<r):∃a:ℕ,three N q r=a:=by
 rw [three,actual_pair N q r hq hr,literal_cycle N (q+r) (by omega),ColorLoops.actual_loop_gram]
 refine ⟨∑p,N^ColorLoops.cycles (ColorLoops.loopPerm (blocks q r) (finRotate (q+r)) p),?_⟩
 push_cast;rfl
lemma complex_read (c:ℂ) (N j:ℕ):(c/(N:ℂ)^j).re=c.re/(N:ℝ)^j:=by
 rw [show (N:ℂ)^j=((N:ℝ)^j:ℝ) by norm_cast,Complex.div_ofReal_re]
lemma mass_limit (j:ℕ) (hj:2≤j):Tendsto (fun N:ℕ=>sigma N j/(N:ℝ)^j) atTop (𝓝 (j:ℝ)):=by
 have h:=Complex.continuous_re.continuousAt.tendsto.comp (normalized_single j hj)
 simpa only [Function.comp_def,complex_read,Complex.natCast_re,sigma] using h
lemma num_limit (q r:ℕ) (hq:2≤q) (hr:2≤r):
 Tendsto (fun N:ℕ=>(three N q r).re/(N:ℝ)^(q+r-1)) atTop (𝓝 ((q:ℝ)*r*(q+r))):=by
 have h:=Complex.continuous_re.continuousAt.tendsto.comp (all_trace_planar q r hq hr)
 have e:(ans q r).re=(q:ℝ)*r*(q+r):=by unfold ans;norm_num [Complex.mul_re]
 simpa only [Function.comp_def,scaled,complex_read,e] using h
theorem unit_planar (q r:ℕ) (hq:2≤q) (hr:2≤r):
 Tendsto (fun N:ℕ=>(N:ℝ)*measuredUnit N q r) atTop (𝓝 (sqrt ((q:ℝ)*r*(q+r)))):=by
 have h0:=mass_limit q hq;have h1:=mass_limit r hr;have h2:=mass_limit (q+r) (by omega)
 have hm:0<(q:ℝ)*r*(q+r):=by
   have hq':0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
   have hr':0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
   positivity
 have hd:=((h0.mul h1).mul h2).sqrt
 push_cast at hd
 have h:=(num_limit q r hq hr).div hd (sqrt_pos.mpr hm).ne'
 rw [show (q:ℝ)*r*(q+r)/sqrt ((q:ℝ)*r*(q+r))=sqrt ((q:ℝ)*r*(q+r)) by
   rw [div_eq_iff (sqrt_pos.mpr hm).ne'];nlinarith only [sq_sqrt hm.le]] at h
 apply h.congr'
 filter_upwards [eventually_ge_atTop 1] with N hn
 have hn':0<(N:ℝ):=by exact_mod_cast (show 0<N from hn)
 have m:0<gram3 N q r:=positive_gram hn q r
 have e:(sigma N q/(N:ℝ)^q)*(sigma N r/(N:ℝ)^r)*(sigma N (q+r)/(N:ℝ)^(q+r))=
  gram3 N q r/((N:ℝ)^(q+r))^2:=by unfold gram3;rw [pow_add];ring
 change (three N q r).re/(N:ℝ)^(q+r-1)/sqrt _=(N:ℝ)*measuredUnit N q r
 rw [e,Real.sqrt_div m.le,Real.sqrt_sq (by positivity),measuredUnit]
 have pw:(N:ℝ)^(q+r)=(N:ℝ)*(N:ℝ)^(q+r-1):=by
   conv_lhs=>rw [show q+r=q+r-1+1 by omega,pow_succ']
 rw [pw];field_simp [hn'.ne',(sqrt_pos.mpr m).ne']
theorem same_bulk_coefficient (q r:ℕ) (hq:2≤q) (hr:2≤r):
 Tendsto (fun N:ℕ=>(N:ℝ)*(measuredUnit N q r-
   Extreme.extremalStrength N q r/Extreme.unitDen N q r)) atTop (𝓝 0):=by
 have h:= (unit_planar q r hq hr).sub_const (sqrt ((q:ℝ)*r*(q+r)))
 rw [sub_self] at h;apply h.congr'
 filter_upwards [eventually_ge_atTop 1] with N hn
 rw [Extreme.normalized_extreme hn q r hq hr,mul_sub]
 field_simp [show (N:ℝ)≠0 by exact_mod_cast (show N≠0 by omega)]
end AdS5CFT4.Protected.ExtremeTrace
#print axioms AdS5CFT4.Protected.ExtremeTrace.same_bulk_coefficient

import AdS5CFT4.Protected.TauBulkResponse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Weak non-supersymmetric Janus. A displaced discontinuity in an
ordinary real marginal coupling changes its source by the signed
strip between the old and new interface. Compute the actual
separated mixed shape variation without multiplying distributions. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusDisplacement
open Real Filter Set MeasureTheory
open scoped Topology Interval
def stripSource (jump h e:ℝ)(f:ℝ→ℝ):ℝ:= -jump*(∫x in (0:ℝ)..(e*h),f x)
theorem actual_step_shape {f:ℝ→ℝ}(hf:Continuous f)(jump h:ℝ):
    HasDerivAt (fun e=>stripSource jump h e f) (-jump*h*f 0) 0:=by
  have J:HasDerivAt (fun x=>∫t in (0:ℝ)..x,f t) (f 0) 0:=
    intervalIntegral.integral_hasDerivAt_right (by simp) hf.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have R:HasDerivAt (fun e:ℝ=>e*h) h 0:=by simpa using (hasDerivAt_id' (0:ℝ)).mul_const h
  have J0:HasDerivAt (fun x=>∫t in (0:ℝ)..x,f t) (f 0) (0*h):=by simpa using J
  have H:=((J0.comp (0:ℝ) R).const_mul (-jump))
  unfold stripSource
  simpa [Function.comp_def,mul_assoc,mul_comm,mul_left_comm] using H
def kernel(C r s t:ℝ):ℝ:=C/(r^2+(s-t)^2)^4
lemma kernel_cont {r:ℝ}(hr:0<r)(C t:ℝ):Continuous (fun s=>kernel C r s t):=by
  unfold kernel
  have D:Continuous (fun s:ℝ=>(r^2+(s-t)^2)^4):=by fun_prop
  have N:∀s:ℝ,(r^2+(s-t)^2)^4≠0:=fun s=>pow_ne_zero _ (by positivity)
  exact (continuous_const : Continuous (fun _:ℝ=>C)).div D N
lemma kernel_t_cont {r:ℝ}(hr:0<r)(C s:ℝ):Continuous (kernel C r s):=by
  unfold kernel
  have D:Continuous (fun t:ℝ=>(r^2+(s-t)^2)^4):=by fun_prop
  have N:∀t:ℝ,(r^2+(s-t)^2)^4≠0:=fun t=>pow_ne_zero _ (by positivity)
  exact (continuous_const : Continuous (fun _:ℝ=>C)).div D N
lemma kernel_bound {r:ℝ}(hr:0<r)(C s t:ℝ):
    ‖kernel C r s t‖≤|C|/r^8:=by
  unfold kernel
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity:0≤(r^2+(s-t)^2)^4)]
  rw [show r^8=(r^2)^4 by ring]
  apply div_le_div_of_nonneg_left (abs_nonneg C) (by positivity)
  simpa using pow_le_pow_left₀ (sq_nonneg r) (le_add_of_nonneg_right (sq_nonneg (s-t))) 4
def pairStrip(C r x y:ℝ):ℝ:=∫s in (0:ℝ)..x,∫t in (0:ℝ)..y,kernel C r s t
def avg(C r x y:ℝ):ℝ:=∫s in (0:ℝ)..1,∫t in (0:ℝ)..1,kernel C r (x*s) (y*t)
theorem actual_pair_rescale(C r x y:ℝ):pairStrip C r x y=x*y*avg C r x y:=by
  unfold pairStrip avg
  have A:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun s=>∫t in (0:ℝ)..y,kernel C r s t) x
  rw [mul_zero,mul_one,smul_eq_mul] at A
  rw [←A]
  have E(s:ℝ):(∫t in (0:ℝ)..y,kernel C r (x*s) t)=y*(∫t in (0:ℝ)..1,kernel C r (x*s) (y*t)):=by
    have J:=intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (kernel C r (x*s)) y
    rw [mul_zero,mul_one,smul_eq_mul] at J
    exact J.symm
  simp_rw [E]
  rw [intervalIntegral.integral_const_mul y]
  ring
theorem avg_bounds {C r:ℝ}(hr:0<r)(hc:0≤C)(x y:ℝ):
    C/(r^2+(|x|+|y|)^2)^4≤avg C r x y ∧ avg C r x y≤C/r^8:=by
  let a:=C/(r^2+(|x|+|y|)^2)^4
  let b:=C/r^8
  have P:∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,a≤kernel C r (x*s) (y*t) ∧ kernel C r (x*s) (y*t)≤b:=by
    intro s hs t ht
    have H:|x*s-y*t|≤|x|+|y|:=by
      calc
        _≤|x*s|+|y*t|:=abs_sub _ _
        _=|x| * s+|y| * t:=by rw [abs_mul,abs_mul,abs_of_nonneg hs.1,abs_of_nonneg ht.1]
        _≤_:=add_le_add (by simpa using mul_le_mul_of_nonneg_left hs.2 (abs_nonneg x)) (by simpa using mul_le_mul_of_nonneg_left ht.2 (abs_nonneg y))
    have Q:(x*s-y*t)^2≤(|x|+|y|)^2:=by
      rw [←sq_abs (x*s-y*t)]
      exact pow_le_pow_left₀ (abs_nonneg _) H 2
    constructor
    · unfold a kernel
      apply div_le_div_of_nonneg_left hc (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) 4
    · unfold b kernel
      apply div_le_div_of_nonneg_left hc (by positivity)
      rw [show r^8=(r^2)^4 by ring]
      exact pow_le_pow_left₀ (sq_nonneg r) (le_add_of_nonneg_right (sq_nonneg _)) 4
  have IA:∀s:ℝ,IntervalIntegrable (fun t=>kernel C r (x*s) (y*t)) volume 0 1:=
    fun s=>((kernel_t_cont hr C (x*s)).comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have C1:Continuous (fun s=>∫t in (0:ℝ)..1,kernel C r (x*s) (y*t)):=by
    apply continuous_iff_continuousAt.mpr
    intro s
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound:=fun _=>|C|/r^8)
    · exact Eventually.of_forall (fun p=>((kernel_t_cont hr C (x*p)).comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun p=>Eventually.of_forall fun v _=>kernel_bound hr C (x*p) (y*v))
    · exact intervalIntegrable_const
    · filter_upwards with v hv
      exact ((kernel_cont hr C (y*v)).comp (continuous_const.mul continuous_id)).continuousAt.tendsto
  have IB:=C1.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have U:∀s∈Icc (0:ℝ) 1,a≤(∫t in (0:ℝ)..1,kernel C r (x*s) (y*t)) ∧
      (∫t in (0:ℝ)..1,kernel C r (x*s) (y*t))≤b:=by
    intro s hs
    constructor
    · have J:=intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c:=a)) (IA s) (fun t ht=>(P s hs t ht).1)
      simpa using J
    · have J:=intervalIntegral.integral_mono_on zero_le_one (IA s) (intervalIntegrable_const (c:=b)) (fun t ht=>(P s hs t ht).2)
      simpa using J
  constructor
  · have J:=intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c:=a)) IB (fun s hs=>(U s hs).1)
    simpa [avg,a] using J
  · have J:=intervalIntegral.integral_mono_on zero_le_one IB (intervalIntegrable_const (c:=b)) (fun s hs=>(U s hs).2)
    simpa [avg,b] using J
theorem actual_shape_mixed {C r:ℝ}(hr:0<r)(hc:0≤C)(jump h k:ℝ):
    Tendsto (fun e:ℝ=>jump^2*pairStrip C r (e*h) (e*k)/e^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (jump^2*h*k*C/r^8)):=by
  have L:Tendsto (fun e:ℝ=>C/(r^2+(|e*h|+|e*k|)^2)^4) (𝓝[≠] 0) (𝓝 (C/r^8)):=by
    have H:ContinuousAt (fun e:ℝ=>C/(r^2+(|e*h|+|e*k|)^2)^4) 0:=by
      have D:Continuous (fun e:ℝ=>(r^2+(|e*h|+|e*k|)^2)^4):=
        (continuous_const.add (((continuous_id.mul_const h).abs.add (continuous_id.mul_const k).abs).pow 2)).pow 4
      have N:(r^2+(|(0:ℝ)*h|+|(0:ℝ)*k|)^2)^4≠0:=by
        simp only [zero_mul,abs_zero,add_zero,zero_pow (by decide:2≠0)]
        positivity
      exact (continuousAt_const : ContinuousAt (fun _:ℝ=>C) 0).div D.continuousAt N
    convert H.continuousWithinAt.tendsto (s:={0}ᶜ) using 2 <;>simp <;>ring
  have A:Tendsto (fun e:ℝ=>avg C r (e*h) (e*k)) (𝓝[≠] 0) (𝓝 (C/r^8)):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L tendsto_const_nhds
    · exact Eventually.of_forall (fun e=>(avg_bounds hr hc (e*h) (e*k)).1)
    · exact Eventually.of_forall (fun e=>(avg_bounds hr hc (e*h) (e*k)).2)
  have H:=A.const_mul (jump^2*h*k)
  rw [show jump^2*h*k*(C/r^8)=jump^2*h*k*C/r^8 by ring] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  have E:e≠0:=he
  rw [actual_pair_rescale]
  field_simp [E] <;>ring
#print axioms actual_step_shape
#print axioms actual_pair_rescale
#print axioms avg_bounds
#print axioms actual_shape_mixed
end AdS5CFT4.Gauge.JanusDisplacement

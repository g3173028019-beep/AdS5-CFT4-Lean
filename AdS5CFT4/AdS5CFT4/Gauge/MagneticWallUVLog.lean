import AdS5CFT4.Gauge.MagneticWallFastDecay
import AdS5CFT4.Gauge.MagneticWallNormalization
import Mathlib.Analysis.Calculus.FDeriv.Measurable
/-! # Actual magnetic UV logarithm and finite-part relation
Proper radius ρ=log r is already Fefferman–Graham radial gauge. Use the
constructed orbit, not a linearized ansatz: m∼M/r⁴ and the transverse and
longitudinal warp slopes have opposite resonant ρm/4 terms. Their two
finite parts have the trace-reversed Einstein sum −1/24. The finite
anisotropy depends on the global solution and boundary scale, not fixed
by the local anomaly. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticWall.Flow
open Real Set Filter MeasureTheory
open scoped Topology
def ren (t:ℝ):=zeta t+t/4
theorem ren_jet (t:ℝ):HasDerivAt ren (H (V0 t)*((1-V0 t)^2/M0 t)+(K (M0 t) (V0 t)+1/4)) t:=by
  apply ((resonance t).fun_add ((hasDerivAt_id' t).div_const 4)).congr_deriv;ring
theorem increment:∃C:ℝ,Tendsto ren atTop (𝓝 C):=by
  obtain ⟨a,C,pa,c,bd⟩:=fast
  have J (t:ℝ):HasDerivAt ren (deriv ren t) t:=(ren_jet t).differentiableAt.hasDerivAt
  have z:IntegrableOn (deriv ren) (Ioi a):=by
    apply ((integrableOn_exp_mul_Ioi (by norm_num : -(2:ℝ)<0) a).const_mul (12*(C^2/6)+11*C)).mono'
    · exact (measurable_deriv ren).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have d:=data.2.2 t;have es:=errors (m:=M0 t) (v:=V0 t) d.1.1.1 d.1.2.1 d.1.1.2 d.1.2.2
      have q0:0≤(1-V0 t)^2/M0 t:=div_nonneg (sq_nonneg _) (magnetic_positive t).le
      have q:=square_small pa c bd ht.le
      have u:=bd t ht.le
      have ee:exp (-3*t)≤exp (-2*t):=exp_le_exp.mpr (by linarith [pa.trans ht.le])
      rw [Real.norm_eq_abs,(ren_jet t).deriv]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_nonneg es.1,abs_of_nonneg q0]
      nlinarith [es.2.2.1,mul_nonneg (sub_nonneg.mpr es.2.1) q0,mul_nonneg c.le (sub_nonneg.mpr ee)]
  exact ⟨_,tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi (fun t _=>J t) z⟩
theorem trace_formula (t:ℝ):
    (A0 t+V0 t-2)/M0 t=(((1-V0 t)*(S (M0 t) (V0 t)-3*V0 t))/M0 t-1/4)/(3+S (M0 t) (V0 t)):=by
  let y:=S (M0 t) (V0 t)
  have p:0≤y:=sqrt_nonneg _
  have sq:y^2=6+3*(V0 t)^2-M0 t/4:=sq_sqrt (rad_pos (v:=V0 t) (show M0 t≤12 from (data.2.2 t).1.2.1)).le
  change ((-2*V0 t+y)+V0 t-2)/M0 t=(((1-V0 t)*(y-3*V0 t))/M0 t-1/4)/(3+y)
  field_simp [(magnetic_positive t).ne',show 3+y≠0 by linarith];ring_nf;rw [sq];ring
theorem quadratic_remainder:Tendsto (fun t=>(1-V0 t)^2/M0 t) atTop (𝓝 0):=by
  obtain ⟨a,C,pa,c,bd⟩:=fast
  apply squeeze_zero' (Eventually.of_forall (fun t=>div_nonneg (sq_nonneg _) (magnetic_positive t).le))
    (eventually_atTop.2 ⟨a,fun t ht=>square_small pa c bd ht⟩)
  simpa using (decay_kernel (a:=0) (k:=-2) (by norm_num)).const_mul (C^2/6)
theorem trace_finite:Tendsto (fun t=>(A0 t+V0 t-2)/M0 t) atTop (𝓝 (-(1/24:ℝ))):=by
  have X:=two_ends (B:=1) one_ne_zero
  have m:=X.2.2.2.2.1;have v:=X.2.2.2.2.2.1
  have R:Tendsto (fun t=>S (M0 t) (V0 t)) atTop (𝓝 3):=by
    have c:Continuous (fun x:E=>S x.1 x.2):=by unfold S rad;fun_prop
    have q:=c.continuousAt.tendsto.comp (m.prodMk_nhds v)
    change Tendsto _ _ (𝓝 (S 0 1)) at q;rw [show S 0 1=3 by norm_num [S,rad]] at q;exact q
  have z:Tendsto (fun t=>(1-V0 t)*(S (M0 t) (V0 t)-3*V0 t)/M0 t) atTop (𝓝 0):=by
    apply squeeze_zero_norm' (a:=fun t=>5*((1-V0 t)^2/M0 t)+(1-V0 t)/12)
    · exact Eventually.of_forall (fun t=>by
        have d:=data.2.2 t;have e:=(errors (m:=M0 t) (v:=V0 t) d.1.1.1 d.1.2.1 d.1.1.2 d.1.2.2).2.2.2
        have w:0≤1-V0 t:=sub_nonneg.mpr d.1.2.2
        rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg w,abs_of_pos (magnetic_positive t),div_le_iff₀ (magnetic_positive t)]
        have e':=mul_le_mul_of_nonneg_left e w
        field_simp [(magnetic_positive t).ne'] at * <;>nlinarith)
    · simpa using (quadratic_remainder.const_mul 5).add ((v.const_sub 1).div_const 12)
  simp_rw [trace_formula]
  convert (z.sub_const (1/4)).div (R.const_add 3) (by norm_num) using 1 <;> norm_num
theorem UV_finite_parts:∃C:ℝ,Tendsto (fun t=>(V0 t-1)/M0 t+t/4) atTop (𝓝 C) ∧
    Tendsto (fun t=>(A0 t-1)/M0 t-t/4) atTop (𝓝 (-C-1/24)):=by
  obtain ⟨C,e⟩:=increment
  refine ⟨C,e,?_⟩
  convert trace_finite.sub e using 1
  · funext t;unfold ren zeta;ring
  · congr 1;ring
#print axioms increment
#print axioms UV_finite_parts
end AdS5CFT4.Gauge.MagneticWall.Flow

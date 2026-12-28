import AdS5CFT4.Gauge.ChaosStarRadial
import AdS5CFT4.Gauge.ChaosStarSource
/-! # Two independent ingoing solutions at fixed complex momentum
At the genuine exceptional point both the dimension-four UV source and
its renormalized finite normalizable coefficient can be prescribed.
This fixed-point nonuniqueness is not by itself a claim that nearby
meromorphic pole and zero loci have been analytically continued. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.VectorShear (zero)
open scoped Topology
def wave (a b:ℂ) (u:ℝ):=a*(seed u:ℂ)+(u:ℂ)^2*soln (a•force) b u
def regularSource (u:ℝ):=(1+u/2-u^2*Real.log u/8:ℝ)
def response (a b:ℂ):= sol (a•force) b zero
theorem wave0 (a b:ℂ):wave a b 0=a:=by simp [wave,seed]
theorem source_value (a b:ℂ):Tendsto (wave a b) (𝓝[>] 0) (𝓝 a):=by
  have C:ContinuousAt (fun u:ℝ=>a*(seed u:ℂ)) 0:=(continuous_const.mul (Complex.continuous_ofReal.comp smooth_seed)).continuousAt
  have D:ContinuousAt (fun u:ℝ=>(u:ℂ)^2*soln (a•force) b u) 0:=(Complex.continuous_ofReal.pow 2).continuousAt.mul (soln_d (a•force) b 0).continuousAt
  have W:ContinuousAt (wave a b) 0:=C.add D
  simpa only [wave0] using W.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
theorem finite_value (a b:ℂ):
    Tendsto (fun u:ℝ=>(wave a b u-a*(regularSource u:ℂ))/(u:ℂ)^2) (𝓝[>] 0) (𝓝 (response a b)):=by
  have t: Tendsto (fun u:ℝ=>((u*Real.log u:ℝ):ℂ)) (𝓝[>] 0) (𝓝 0):=by
    have z:Continuous (fun u:ℝ=>((u*Real.log u:ℝ):ℂ)):=Complex.continuous_ofReal.comp Real.continuous_mul_log
    simpa only [zero_mul,ofReal_zero] using z.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  have N: Tendsto (soln (a•force) b) (𝓝[>] 0) (𝓝 (response a b)):=by
    have h:soln (a•force) b 0=response a b:=agrees (a•force) b zero
    rw [←h];exact (soln_d _ _ 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have l: Tendsto (fun u:ℝ=> a*((u*Real.log u:ℝ):ℂ)/48+soln (a•force) b u) (𝓝[>] 0) (𝓝 (response a b)):=by simpa using ((t.const_mul a).div_const (48:ℂ)).add N
  apply l.congr';filter_upwards [self_mem_nhdsWithin] with u hu
  change 0<u at hu
  unfold wave regularSource seed
  push_cast;field_simp [ofReal_ne_zero.mpr hu.ne'];ring
theorem rad_split (a b:ℂ):sol (a•force) b=a•sol force 0+b•profile:=by
  have C:ContinuousMap.const _ b=b•(1:S):=by ext x;simp
  have e:inhom (a•force) b=a•inhom force 0+b•(1:S):=by
    simp [inhom,C,map_smul,add_comm]
  unfold sol;rw [e,map_add,map_smul,map_smul];rfl
theorem nonzero_normal:profile zero≠0:=by intro z;have p:=lower zero;rw [z,zero_re] at p;norm_num at p
theorem response_formula (a b:ℂ):response a b=a*(sol force 0 zero)+b*(profile zero):=by
  unfold response;rw [rad_split];rfl
theorem independent (src vev:ℂ):∃!b:ℂ,response src b=vev:=by
  refine ⟨(vev-src*sol force 0 zero)/profile zero,?_,?_⟩
  · change response src _=vev;rw [response_formula];field_simp [nonzero_normal];ring
  · intro b h;rw [response_formula] at h;apply (eq_div_iff nonzero_normal).mpr;linear_combination h
#print axioms finite_value
#print axioms independent
end AdS5CFT4.Gauge.Chaos.Star

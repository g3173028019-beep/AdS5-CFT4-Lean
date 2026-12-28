import AdS5CFT4.Protected.BoundaryPhotonLogLimit
import AdS5CFT4.Protected.BoundaryPhotonRate
import AdS5CFT4.Protected.BoundaryPhotonOnShell

/-! Actual unit-source UV renormalization at nonzero Euclidean
momentum. Choose local finite counterterm scheme with c=finiteC,
so the scalar transverse coefficient is C log(μ/q), C=L/g₅²>0.
The counterterm acts on the true cutoff source Φ(ε), not an
unjustified replacement of Φ by 1 next to a divergent log. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real MeasureTheory Filter Set
open scoped Topology
lemma arg_log{q z:ℝ}(hq:0<q)(hz:0<z):log (arg q z)=2*(log q+log z-log 2):=by
  unfold arg
  rw [log_div (by positivity) (by norm_num),log_mul (pow_ne_zero _ hq.ne') (pow_ne_zero _ hz.ne'),log_pow,log_pow,
    show (4:ℝ)=2^2 by norm_num,log_pow]
  ring

theorem actual_profile_log_rate{q:ℝ}(hq:0<q):
    Tendsto (fun z:ℝ=>(profile q z-1)*log z) (𝓝[>] 0) (𝓝 0):=by
  have H:=actual_log_source_loss.comp (arg_UV hq)
  have P:=actual_unit_boundary hq
  have C:=((tendsto_const_nhds (x:=(1:ℝ))).sub P).mul_const (log q-log 2)
  have D:= (H.const_mul (-(1/2:ℝ))).add C
  have E:Tendsto (fun z:ℝ=> -(1/2:ℝ)*((1-moment 0 (arg q z))*log (arg q z))+(1-profile q z)*(log q-log 2))
      (𝓝[>] 0) (𝓝 0):=by simpa only [mul_zero,sub_self,zero_mul,add_zero,Function.comp_apply] using D
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  rw [arg_log hq hz];unfold profile;ring

def bareKernel(C q z:ℝ):ℝ:= -C*slope q z/z/q^2
def counter(C μ z:ℝ):ℝ:=C*(log (z*μ)-(log 2+finiteC))
def unitRenorm(C μ q z:ℝ):ℝ:=bareKernel C q z+counter C μ z
def fullRenorm(C μ q z:ℝ):ℝ:=profile q z*bareKernel C q z+(profile q z)^2*counter C μ z
lemma bare_read(C:ℝ){q z:ℝ}(hq:0<q)(hz:0<z):bareKernel C q z=C/2*moment 1 (arg q z):=by
  unfold bareKernel slope;field_simp [hq.ne',hz.ne'] <;> ring
lemma unit_read(C μ:ℝ){q z:ℝ}(hq:0<q)(hz:0<z)(hμ:0<μ):unitRenorm C μ q z=
    C/2*(moment 1 (arg q z)+log (arg q z)-2*finiteC)+C*log (μ/q):=by
  unfold unitRenorm counter
  rw [bare_read C hq hz,arg_log hq hz,log_mul hz.ne' hμ.ne',log_div hμ.ne' hq.ne'];ring

theorem actual_unit_renormalized(C μ q:ℝ)(hμ:0<μ)(hq:0<q):Tendsto (unitRenorm C μ q) (𝓝[>] 0) (𝓝 (C*log (μ/q))):=by
  have H:=actual_K0_log_finite.comp (arg_UV hq)
  have T:=((H.sub_const (2*finiteC)).const_mul (C/2)).add_const (C*log (μ/q))
  have J:Tendsto (fun z:ℝ=>C/2*(moment 1 (arg q z)+log (arg q z)-2*finiteC)+C*log (μ/q))
     (𝓝[>] 0) (𝓝 (C*log (μ/q))):=by simpa using T
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz using (unit_read C μ hq hz hμ).symm
lemma actual_counter_loss(C μ q:ℝ)(hμ:0<μ)(hq:0<q):
    Tendsto (fun z:ℝ=>(profile q z-1)*counter C μ z) (𝓝[>] 0) (𝓝 0):=by
  have A:=actual_profile_log_rate hq
  have B:=((actual_unit_boundary hq).sub_const 1).mul_const (log μ-log 2-finiteC)
  have H:=((A.add B).const_mul C)
  have J:Tendsto (fun z:ℝ=>C*((profile q z-1)*log z+(profile q z-1)*(log μ-log 2-finiteC))) (𝓝[>] 0) (𝓝 0):=by simpa using H
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z hz
  unfold counter;rw [log_mul hz.ne' hμ.ne'];ring

theorem actual_cutoff_renormalized(C μ q:ℝ)(hμ:0<μ)(hq:0<q):Tendsto (fullRenorm C μ q) (𝓝[>] 0) (𝓝 (C*log (μ/q))):=by
  have H:=(actual_unit_boundary hq).mul (actual_unit_renormalized C μ q hμ hq)
  have J:=(actual_unit_boundary hq).mul (actual_counter_loss C μ q hμ hq)
  have K:=H.add J
  have E:Tendsto (fun z:ℝ=>profile q z*unitRenorm C μ q z+profile q z*((profile q z-1)*counter C μ z))
      (𝓝[>] 0) (𝓝 (C*log (μ/q))):=by simpa using K
  apply E.congr'
  exact Eventually.of_forall fun z=>by unfold unitRenorm fullRenorm;ring

def regulatedAction(C q ε:ℝ):ℝ:=C/2*(∫z in Ioi ε,energy q z)
def renormalizedAction(C μ q ε:ℝ):ℝ:=regulatedAction C q ε+q^2/2*(profile q ε)^2*counter C μ ε
lemma actual_action_readout(C μ:ℝ){q ε:ℝ}(hq:0<q)(hε:0<ε):renormalizedAction C μ q ε=q^2/2*fullRenorm C μ q ε:=by
  unfold renormalizedAction regulatedAction fullRenorm bareKernel
  rw [actual_on_shell_radial hq hε];unfold boundaryFlux
  field_simp [hq.ne',hε.ne'] <;> ring

theorem actual_action_limit(C μ q:ℝ)(hμ:0<μ)(hq:0<q):
    Tendsto (renormalizedAction C μ q) (𝓝[>] 0) (𝓝 (q^2*C/2*log (μ/q))):=by
  have H:=(actual_cutoff_renormalized C μ q hμ hq).const_mul (q^2/2)
  have J:Tendsto (fun ε:ℝ=>q^2/2*fullRenorm C μ q ε) (𝓝[>] 0) (𝓝 (q^2*C/2*log (μ/q))):=by convert H using 1 <;>ring
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε using (actual_action_readout C μ hq hε).symm
#print axioms actual_profile_log_rate
#print axioms actual_cutoff_renormalized
#print axioms actual_action_limit
end AdS5CFT4.Protected.BoundaryPhoton

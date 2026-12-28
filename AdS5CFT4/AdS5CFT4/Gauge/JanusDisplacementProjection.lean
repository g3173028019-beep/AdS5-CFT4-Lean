import AdS5CFT4.Gauge.JanusDisplacementNormalization
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Normal momentum projection of the actual four-dimensional
marginal q⁴ log(q²) response. Work on s=|p|²>0 and take three
derivatives before the normal momentum integral, removing exactly
the polynomial contact ambiguity through degree two in s. -/
noncomputable section
namespace AdS5CFT4.Gauge.JanusDisplacement
open Real Filter Set MeasureTheory
open scoped Topology
def logKernel(s:ℝ):ℝ:=s^2*log s
def logD(s:ℝ):ℝ:=2*s*log s+s
def logDD(s:ℝ):ℝ:=2*log s+3
def logDDD(s:ℝ):ℝ:=2/s
theorem log_jet {s:ℝ}(hs:0<s):
    HasDerivAt logKernel (logD s) s ∧ HasDerivAt logD (logDD s) s ∧ HasDerivAt logDD (logDDD s) s:=by
  have P:=hasDerivAt_log hs.ne'
  refine ⟨?_,?_,?_⟩
  · convert ((hasDerivAt_pow 2 s).mul P) using 1
    · rfl
    · unfold logD;field_simp [hs.ne'] <;>ring
  · convert (((hasDerivAt_id' s).const_mul 2).mul P).add (hasDerivAt_id' s) using 1
    · rfl
    · unfold logDD;field_simp [hs.ne'] <;>ring
  · convert (P.const_mul 2).add (hasDerivAt_const s (3:ℝ)) using 1
    · rfl
    · unfold logDDD
      ring
theorem log_actual_third {s:ℝ}(hs:0<s):deriv (deriv (deriv logKernel)) s=logDDD s:=by
  have H:deriv logKernel=ᶠ[𝓝 s] logD:=by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact (log_jet hu).1.deriv
  have K:deriv (deriv logKernel)=ᶠ[𝓝 s]logDD:=by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have J:deriv logKernel=ᶠ[𝓝 u]logD:=by
      filter_upwards [Ioi_mem_nhds (show 0<u from hu)] with v hv
      exact (log_jet hv).1.deriv
    rw [J.deriv_eq]
    exact (log_jet hu).2.1.deriv
  rw [K.deriv_eq]
  exact (log_jet hs).2.2.deriv
theorem normal_integral {s:ℝ}(hs:0<s):
    Integrable (fun k:ℝ=>1/(k^2+s)) ∧ (∫k:ℝ,1/(k^2+s))=π/sqrt s:=by
  have P:0<sqrt s:=sqrt_pos.2 hs
  have A:=Measure.integral_comp_mul_left (fun k:ℝ=>(1+k^2)⁻¹) (1/sqrt s)
  have E:(fun k:ℝ=>1/(k^2+s))=fun k=>1/s*(1+(1/sqrt s*k)^2)⁻¹:=by
    funext k
    field_simp [P.ne',hs.ne',show k^2+s≠0 by positivity,show 1+(1/sqrt s*k)^2≠0 by positivity]
    rw [sq_sqrt hs.le] <;>ring
  rw [E]
  constructor
  · exact ((integrable_inv_one_add_sq.comp_mul_left' (one_div_pos.mpr P).ne').const_mul (1/s))
  · rw [integral_const_mul,A,integral_univ_inv_one_add_sq]
    simp [abs_of_pos P,smul_eq_mul]
    field_simp [hs.ne',P.ne'] <;>rw [sq_sqrt hs.le] <;>ring
def boundary4(C s:ℝ):ℝ:= -π^2*C/192*logKernel s
def boundary3(C s:ℝ):ℝ:= -π^2*C/360*(s^2*sqrt s)
def projectedThird(C s:ℝ):ℝ:=∫k:ℝ,(-π^2*C/192)*logDDD (k^2+s)/(2*π)
theorem actual_projected_third {s:ℝ}(hs:0<s)(C:ℝ):
    projectedThird C s= -π^2*C/(192*sqrt s):=by
  unfold projectedThird logDDD
  have E:(fun k:ℝ=>(-π^2*C/192)*(2/(k^2+s))/(2*π))=
      fun k=> (-π*C/192)*(1/(k^2+s)):=by
    funext k
    field_simp [pi_ne_zero,show k^2+s≠0 by positivity] <;>ring
  rw [E,integral_const_mul,(normal_integral hs).2]
  ring
theorem power_jet {s:ℝ}(hs:0<s):
    HasDerivAt (fun x:ℝ=>x^2*sqrt x) ((5/2)*s*sqrt s) s ∧
    HasDerivAt (fun x:ℝ=>(5/2)*x*sqrt x) ((15/4)*sqrt s) s ∧
    HasDerivAt (fun x:ℝ=>(15/4)*sqrt x) ((15/8)/sqrt s) s:=by
  have P:=hasDerivAt_sqrt hs.ne'
  have K:0<sqrt s:=sqrt_pos.2 hs
  refine ⟨?_,?_,?_⟩
  · convert (hasDerivAt_pow 2 s).mul P using 1
    norm_num
    field_simp [K.ne']
    rw [sq_sqrt hs.le]
    ring
  · convert (((hasDerivAt_id' s).const_mul (5/2)).mul P) using 1
    norm_num
    field_simp [K.ne']
    nlinarith only [sq_sqrt hs.le]
  · convert P.const_mul (15/4) using 1
    · field_simp [K.ne'] <;>ring
theorem actual_boundary3_third {s:ℝ}(hs:0<s)(C:ℝ):
    deriv (deriv (deriv (boundary3 C))) s=projectedThird C s:=by
  let a:= -π^2*C/360
  have E:deriv (deriv (boundary3 C))=ᶠ[𝓝 s](fun x=>a*((15/4)*sqrt x)):=by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    have J:deriv (boundary3 C)=ᶠ[𝓝 u](fun x=>a*((5/2)*x*sqrt x)):=by
      filter_upwards [Ioi_mem_nhds (show 0<u from hu)] with v hv
      exact ((power_jet hv).1.const_mul a).deriv
    rw [J.deriv_eq]
    exact ((power_jet hu).2.1.const_mul a).deriv
  rw [E.deriv_eq,show deriv (fun x=>a*((15/4)*sqrt x)) s=a*((15/8)/sqrt s) from ((power_jet hs).2.2.const_mul a).deriv,
    actual_projected_third hs]
  unfold a
  ring
#print axioms log_actual_third
#print axioms normal_integral
#print axioms actual_projected_third
#print axioms actual_boundary3_third
end AdS5CFT4.Gauge.JanusDisplacement

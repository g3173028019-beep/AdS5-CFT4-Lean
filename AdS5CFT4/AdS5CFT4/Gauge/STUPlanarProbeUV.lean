import AdS5CFT4.Gauge.STUPlanarProbeBarrier
import AdS5CFT4.Gauge.ChemicalProbeRunaway
/-! The actual charged STU probe's grand potential shares the
earlier neutral-probe *mathematical* UV radial kernel with an
effective coefficient h_eff^4=h^6/(h²+q), but its physical
metric, WZ and chemical potential were independently derived.
Reuse the real limit rather than re-prove it. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUPlanarProbe
open Real Filter Set
open scoped Topology
def effectiveH(q h:ℝ):ℝ:=sqrt (sqrt (h^6/(h^2+q)))
theorem effective_four {q h:ℝ}(hq:0≤q)(hh:0<h):
    effectiveH q h^4=h^6/(h^2+q):=by
  unfold effectiveH
  rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
theorem actual_UV_kernel {q h T r:ℝ}(hq:0≤q)(hh:0<h)(hr:0<r):
    potential q h T r=ChemicalProbe.grand T (effectiveH q h) r (μ q h) (μ q h)+
      T*(h^4-(effectiveH q h)^4):=by
  have E:grandE q h r=ChemicalProbe.lapse (effectiveH q h) r-(μ q h)^2:=by
    rw [E_explicit hq hh hr,ChemicalProbe.lapse,effective_four hq hh]
    field_simp [hr.ne',show h^2+q≠0 by positivity] <;>ring
  rw [ChemicalProbe.actual_grand_trial]
  unfold potential Ct
  rw [E]
  ring
theorem actual_UV_limit {q h T:ℝ}(hq:0≤q)(hh:0<h):
    Tendsto (fun r=>potential q h T r/r^2) atTop (𝓝 (-T*(μ q h)^2/2)):=by
  have P:=ChemicalProbe.actual_grand_limit T (effectiveH q h) (μ q h)
  have C:Tendsto (fun r:ℝ=>T*(h^4-(effectiveH q h)^4)/r^2) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv,inv_pow] using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2).const_mul
      (T*(h^4-(effectiveH q h)^4))
  have K:=P.add C
  simp only [add_zero] at K
  apply K.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [actual_UV_kernel hq hh hr,add_div]
theorem actual_UV_unbounded {q h T:ℝ}(hq:0<q)(hh:0<h)(ht:0<T):
    Tendsto (potential q h T) atTop atBot:=by
  have B:0<(μ q h)^2:=by rw [μsq hq.le hh];positivity
  have M:μ q h≠0:=by intro E;rw [E] at B;norm_num at B
  have L:=ChemicalProbe.actual_grand_unbounded ht M (effectiveH q h)
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [(tendsto_atBot.mp L) (b-T*(h^4-(effectiveH q h)^4)),eventually_gt_atTop (0:ℝ)] with r hr hp
  rw [actual_UV_kernel hq.le hh hp]
  linarith
#print axioms actual_UV_kernel
#print axioms actual_UV_limit
#print axioms actual_UV_unbounded
end AdS5CFT4.Gauge.STUPlanarProbe

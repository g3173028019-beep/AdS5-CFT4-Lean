import AdS5CFT4.Gauge.STUCriticalAbsorption
/-! True UV readout of the regular spectral flux including the
metric shift and unit external source, before taking ω→0. The
assumed regular ingoing-normalizable family is explicitly separated
from the ordered limit proof. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUCritical
open Real Filter Set
open scoped Topology
def measuredOptical {q M h ω:ℝ}(a:Mode q M h ω)(G:ℝ)(Vr Vi:ℝ→ℝ)(r:ℝ):ℝ:=
    -(power a r+2*sqrt (M*q)*(a.u r*Vi r-a.v r*Vr r))/
      (16*π*G*ω*(a.u r^2+a.v r^2))
theorem actual_UV_spectral {q M h ω G:ℝ}(a:Mode q M h ω)(gp:0<G)(wn:ω≠0)
    (K:kinetic q M h=0)(Vr Vi:ℝ→ℝ)
    (U:Tendsto a.u atTop (𝓝 1))(V:Tendsto a.v atTop (𝓝 0))
    (RU:Tendsto Vr atTop (𝓝 0))(RV:Tendsto Vi atTop (𝓝 0)):
    Tendsto (measuredOptical a G Vr Vi) atTop (𝓝 (alpha q h/(16*π*G)*(a.u h^2+a.v h^2))):=by
  have Q:=((U.mul RV).sub (V.mul RU)).const_mul (2*sqrt (M*q))
  have P:= (U.pow 2).add (V.pow 2)
  have Q0:Tendsto (fun r=>2*sqrt (M*q)*(a.u r*Vi r-a.v r*Vr r)) atTop (𝓝 0):=by simpa using Q
  have P0:Tendsto (fun r=>a.u r^2+a.v r^2) atTop (𝓝 1):=by simpa using P
  have F:Tendsto (power a) atTop (𝓝 (-ω*alpha q h*(a.u h^2+a.v h^2))):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop h] with r hr
    exact (actual_horizon_power a hr K).symm
  have D:16*π*G*ω*1≠0:=mul_ne_zero (mul_ne_zero (by positivity [pi_pos]) wn) one_ne_zero
  have T:=((F.add Q0).neg).div (P0.const_mul (16*π*G*ω)) D
  simp only [add_zero,mul_one] at T
  have E: -(-ω*alpha q h*(a.u h^2+a.v h^2))/(16*π*G*ω)=alpha q h/(16*π*G)*(a.u h^2+a.v h^2):=by
    field_simp [wn,gp.ne',pi_ne_zero]
    <;>ring
  rw [E] at T
  exact T
theorem actual_ordered_DC {h x G:ℝ}(hp:0<h)(xp:0<x)(gp:0<G)
    (a:(ω:ℝ)→Mode (h^2*x^2) (h^4*(1+x^2)) h ω)
    (Vr Vi:ℝ→ℝ→ℝ)
    (uv:∀ω:ℝ,ω≠0→Tendsto (a ω).u atTop (𝓝 1)∧Tendsto (a ω).v atTop (𝓝 0)∧
      Tendsto (Vr ω) atTop (𝓝 0)∧Tendsto (Vi ω) atTop (𝓝 0))
    (U:Tendsto (fun ω=>(a ω).u h) (𝓝[≠] 0) (𝓝 (zeroGauge (h^2*x^2) h)))
    (V:Tendsto (fun ω=>(a ω).v h) (𝓝[≠] 0) (𝓝 0)):
    Tendsto (fun ω:ℝ=>limUnder atTop (measuredOptical (a ω) G (Vr ω) (Vi ω))) (𝓝[≠] 0)
      (𝓝 (sigmaQ G h x)):=by
  have T:=( (U.pow 2).add (V.pow 2)).const_mul (alpha (h^2*x^2) h/(16*π*G))
  norm_num at T
  rw [actual_regular_DC_coefficient hp xp gp] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with ω H
  have N:ω≠0:=H
  obtain ⟨U0,V0,R0,I0⟩:=uv ω N
  exact (actual_UV_spectral (a ω) gp N (actual_horizon_kinetic hp) (Vr ω) (Vi ω) U0 V0 R0 I0).limUnder_eq.symm
#print axioms actual_UV_spectral
#print axioms actual_ordered_DC
end AdS5CFT4.Gauge.STUCritical

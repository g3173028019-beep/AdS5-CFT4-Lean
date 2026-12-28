import AdS5CFT4.Gauge.CartanChiralAction
import AdS5CFT4.Gauge.CartanChiralSingleState
/-! Exact linear parity-odd response to a weak third-Cartan magnetic
source B at fixed singly charged second-Cartan STU background.
The actual first-Cartan normalizable potential is analytic at
the positive horizon, has zero boundary source, and solves the
original action's mixed CS Maxwell equation. This is a first-order
cross-flavor perturbation, not nonlinear magnetic backreaction. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanChiral
open Real Set Filter AdS5CFT4.Moduli.STU
open scoped Topology
def responsePotential (L H q B r:ℝ):ℝ:=
  B*L^3*canonicalMu L H q/(2*(H^2+q))*log (1+(H^2+q)/r^2)
def responseDerivative (L H q B r:ℝ):ℝ:= -B*L^3*canonicalMu L H q/(r*(r^2+H^2+q))
theorem response_jet {L H q B r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (rp:0<r):
    HasDerivAt (responsePotential L H q B) (responseDerivative L H q B r) r:=by
  let C:=H^2+q
  have Cp:0<C:=by unfold C;positivity
  have P:0<1+C/r^2:=by positivity
  have d:HasDerivAt (fun t:ℝ=>1+C/t^2) (-2*C/r^3) r:=by
    apply (((hasDerivAt_const r C).fun_div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 rp.ne')).const_add 1).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [rp.ne'] <;>ring
  unfold responsePotential responseDerivative
  apply ((d.log P.ne').const_mul (B*L^3*canonicalMu L H q/(2*C))).congr_deriv
  have p:0<r^2+C:=by positivity
  change B*L^3*canonicalMu L H q/(2*C)*(-2*C/r^3/(1+C/r^2))= -B*L^3*canonicalMu L H q/(r*(r^2+H^2+q))
  have E:1+C/r^2=(r^2+C)/r^2:=by field_simp [rp.ne'] <;>ring
  rw [E]
  rw [show r^2+H^2+q=r^2+C by unfold C;ring]
  field_simp [Cp.ne',p.ne',rp.ne'] <;>ring
theorem response_flux_exact {L H q B r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (rp:0<r):
    singleK L H q r*responseDerivative L H q B r= -B*electricPot L H q r:=by
  unfold singleK responseDerivative electricPot
  have A:0<r^2+q:=by positivity
  have D:0<r^2+H^2+q:=by positivity
  field_simp [lp.ne',A.ne',D.ne',rp.ne'] <;>ring
def originalRadialP (L H q B r:ℝ):ℝ:=
  radialK (U (singleQ q) (singleM H q) L r) (V (singleQ q) (singleM H q) L r)
    (W (singleQ q) L r) (lX (singleQ q) 0 r)*deriv (responsePotential L H q B) r
theorem original_radial_flux {L H q B r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (hr:H<r):
    originalRadialP L H q B r= -B*A0 (singleQ q) (singleM H q) L H 1 r:=by
  unfold originalRadialP
  rw [actual_singleK lp hp qp hr,(response_jet lp hp qp (hp.trans hr)).deriv,
    actual_electricPot lp hp qp (hp.trans hr)]
  exact response_flux_exact lp hp qp (hp.trans hr)
theorem original_CME_Maxwell {L H q B r:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q) (hr:H<r):
    HasDerivAt (originalRadialP L H q B) (-B*ED (singleQ q) (singleM H q) L r 1) r ∧
    deriv (originalRadialP L H q B) r+3*(1/3:ℝ)*B*ED (singleQ q) (singleM H q) L r 1=0:=by
  have J:=((true_Ajet (hp.trans hr) (single_nonneg qp) (singleM H q) L H 1).const_mul (-B))
  have E:(originalRadialP L H q B)=ᶠ[𝓝 r]
      (fun t=>-B*A0 (singleQ q) (singleM H q) L H 1 t):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact original_radial_flux lp hp qp ht
  have F:=J.congr_of_eventuallyEq E
  exact ⟨F,by rw [F.deriv];ring⟩
theorem response_uv (L H q B:ℝ):
    Tendsto (responsePotential L H q B) atTop (𝓝 0):=by
  have A:Tendsto (fun r:ℝ=>(H^2+q)/r^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_pow₀ (by decide : (2:ℕ)≠0))
  have B0: Tendsto (fun r:ℝ=>1+(H^2+q)/r^2) atTop (𝓝 1):=by simpa using A.const_add 1
  unfold responsePotential
  simpa using (B0.log one_ne_zero).const_mul (B*L^3*canonicalMu L H q/(2*(H^2+q)))
theorem flux_uv {L H q B:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q):
    Tendsto (originalRadialP L H q B) atTop (𝓝 (-B*canonicalMu L H q)):=by
  apply ((electric_uv L H q).const_mul (-B)).congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  rw [original_radial_flux lp hp qp hr,actual_electricPot lp hp qp (hp.trans hr)]
theorem regular_horizon {L H q B:ℝ} (lp:0<L) (hp:0<H) (qp:0≤q):
    HasDerivAt (responsePotential L H q B) (responseDerivative L H q B H) H ∧
    Tendsto (originalRadialP L H q B) (𝓝[>] H) (𝓝 0):=by
  refine ⟨response_jet lp hp qp hp,?_⟩
  have C:ContinuousAt (electricPot L H q) H:=by
    unfold electricPot
    fun_prop (disch := positivity)
  have P:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  rw [electric_horizon] at P
  have E:=P.const_mul (-B)
  apply (show Tendsto (fun r=>-B*electricPot L H q r) (𝓝[>] H) (𝓝 0) by simpa using E).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [original_radial_flux lp hp qp hr,actual_electricPot lp hp qp (hp.trans hr)]
#print axioms response_jet
#print axioms original_CME_Maxwell
#print axioms response_uv
#print axioms regular_horizon
end AdS5CFT4.Gauge.CartanChiral
